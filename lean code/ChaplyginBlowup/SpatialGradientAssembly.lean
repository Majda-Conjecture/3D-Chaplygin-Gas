import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.SpatialTestDerivative
import ChaplyginBlowup.UnweightedMassVariational
import ChaplyginBlowup.NewtonianPoisson

/-! Actual component maps and the reconstruction of a weak spatial gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup

open Acoustic Helmholtz Newtonian TimeSobolev

local notation "L²s" => HilbertSpatialL2 ℝ

def spatialAxisInsert (i : Fin 3) : L²s →L[ℝ] SpatialL2 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).compLpL 2 (volume : Measure Space)

def spatialComponent (i : Fin 3) : SpatialL2 →L[ℝ] L²s :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).compLpL 2 (volume : Measure Space)

theorem spatialAxisInsert_ae (i : Fin 3) (a : L²s) :
    spatialAxisInsert i a =ᵐ[volume] fun x => a x • axis i :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)).coeFn_compLpL a

theorem spatialComponent_ae (i : Fin 3) (q : SpatialL2) :
    spatialComponent i q =ᵐ[volume] fun x => q x i :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).coeFn_compLpL q

theorem spatialAxisInsert_translate (i : Fin 3) (d : Space) (a : L²s) :
    spatialAxisInsert i (translateSpatialL2 d a) = translateSpatialL2 d (spatialAxisInsert i a) :=
  (spatialTranslate_compLpL_eq ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)) d a).symm

theorem spatialTest_lineDeriv_axis_eq (φ : ScalarTest) (i : Fin 3) :
    (TestFunction.lineDerivCLM (k := ⊤) ℝ (axis i) φ : ScalarTest) = coordinateTest φ i := by
  apply DFunLike.ext
  intro x
  change (TestFunction.lineDerivCLM (k := ⊤) ℝ (axis i) φ : ScalarTest) x =
    fderiv ℝ (φ : Space → ℝ) x (axis i)
  have hEq : (TestFunction.lineDerivCLM (k := ⊤) ℝ (axis i) φ : ScalarTest) x =
      lineDeriv ℝ (φ : Space → ℝ) x (axis i) :=
    TestFunction.lineDerivCLM_apply_of_le (by simp)
  exact hEq.trans (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

theorem testGradient_eq_sum_spatialAxis (φ : ScalarTest) :
    testGradient volume φ = ∑ i : Fin 3, spatialAxisInsert i (spatialTestL2 (coordinateTest φ i)) := by
  have h (i : Fin 3) :
      spatialAxisInsert i (spatialTestL2 (coordinateTest φ i)) =ᵐ[volume]
        fun x => gradient φ x i • axis i := by
    filter_upwards [spatialAxisInsert_ae i (spatialTestL2 (coordinateTest φ i)),
      spatialTestL2_ae (coordinateTest φ i)] with x h₁ h₂
    rw [h₁,h₂,coord_eq_grad]
  apply Lp.ext
  filter_upwards [testGradient_ae volume φ,ae_all_iff.mpr h,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 =>
      spatialAxisInsert i (spatialTestL2 (coordinateTest φ i)))] with x h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [h₂]
  simpa [axis] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient φ x)).symm

set_option maxHeartbeats 3000000 in
/-- The vector of the genuine L² weak partial derivatives is in the
closure of compact smooth gradients. -/
theorem mem_gradientSpace_of_weakDerivatives {a : L²s} (da : Fin 3 → L²s)
    (hda : ∀ i, IsSpatialWeakDerivative (axis i) a (da i)) :
    (∑ i : Fin 3, spatialAxisInsert i (da i)) ∈ gradientSpace (volume : Measure Space) := by
  let W := gradientSpace (volume : Measure Space)
  let B (n : ℕ) (z : L²s) : SpatialL2 :=
    ∑ i : Fin 3, spatialAxisInsert i (spatialMollifierDerivative n (axis i) z)
  have hBcontinuous (n : ℕ) : Continuous (B n) :=
    continuous_finsetSum _ fun i _ =>
      (spatialAxisInsert i).continuous.comp (spatialMollifierDerivative n (axis i)).continuous
  have hFixed (n : ℕ) (z : L²s) : W.starProjection (B n z) = B n z := by
    refine (denseRange_spatialTestL2 (K := ℝ)).induction_on z
      (isClosed_eq (W.starProjection.continuous.comp (hBcontinuous n)) (hBcontinuous n)) ?_
    intro φ
    have hRep : B n (spatialTestL2 φ) = spatialMollifier n (testGradient volume φ) := by
      rw [testGradient_eq_sum_spatialAxis,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hφ := spatialTestL2_hasWeakDerivative (axis i) φ
      rw [spatialTest_lineDeriv_axis_eq] at hφ
      rw [spatialMollifierDerivative_eq_of_weakDerivative n hφ,
        spatialMollifier_map_commuting_translation n _ (spatialAxisInsert_translate i)]
    have hφW : testGradient volume φ ∈ W :=
      (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
        (Submodule.subset_span ⟨φ,φ.contDiff,φ.hasCompactSupport,testGradient_ae volume φ⟩)
    rw [hRep,spatialMollifier_map_commuting_translation n W.starProjection gradientProjection_translate,
      W.starProjection_eq_self_iff.2 hφW]
  have hEach (i : Fin 3) :
      Tendsto (fun n => spatialAxisInsert i (spatialMollifierDerivative n (axis i) a)) atTop
        (𝓝 (spatialAxisInsert i (da i))) := by
    simp_rw [fun n => spatialMollifierDerivative_eq_of_weakDerivative n (hda i)]
    exact ((spatialAxisInsert i).continuous.tendsto (da i)).comp (spatialMollifier_tendsto (da i))
  have hLim : Tendsto (fun n => B n a) atTop (𝓝 (∑ i : Fin 3, spatialAxisInsert i (da i))) :=
    tendsto_finsetSum _ fun i _ => hEach i
  apply W.starProjection_eq_self_iff.1
  have hp := (W.starProjection.continuous.tendsto _).comp hLim
  simp only [Function.comp_def,hFixed] at hp
  exact tendsto_nhds_unique hp hLim

end ChaplyginBlowup
