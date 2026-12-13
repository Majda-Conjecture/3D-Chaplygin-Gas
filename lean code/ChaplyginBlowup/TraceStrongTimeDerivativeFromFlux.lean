import ChaplyginBlowup.TraceStrongTimeDerivativeFromBalance
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.SpatialWeakCommutator

/-! A flux whose weak spatial derivatives have continuous traces gives the
actual divergence in the strong time equation without changing solutions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 7000000 in
/-- The time rate is the given source plus the divergence of the original
flux, formed from its genuine weak derivatives. The time derivative is
taken within the closed slab, including its endpoints. -/
theorem WeakBalanceOn.trace_hasDerivWithinAt_of_spatialFluxTraces
    {T : ℝ} (hT : 0 < T) {u b : SpaceTime → ℝ} {V : SpaceTime → Space}
    (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U B : Trace T ScalarL2) (A : List Space → Trace T (HilbertSpatialL2 Space))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] traceToLp hT.le (A []) t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] traceToLp hT.le B t)
    (hA : ∀ t, HasSpatialWeakDerivativesTo 1 (fun w => A w t))
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT.le U)
      (B t+∑ i : Fin 3, spatialComponent i (A [axis i] t)) (Icc 0 T) t := by
  let D (i : Fin 3) : Trace T ScalarL2 :=
    (spatialComponent i).compLeftContinuous ℝ (Icc (0:ℝ) T) (A [axis i])
  let G := B+∑ i : Fin 3,D i
  have hG (s : Icc (0:ℝ) T) : G s = B s+∑ i : Fin 3, spatialComponent i (A [axis i] s) := by
    change (ContinuousMap.evalCLM ℝ s) (B+∑ i : Fin 3,D i) = _
    rw [map_add,map_sum]
    rfl
  rw [← hG]
  refine h.trace_hasDerivWithinAt_of_flux_pairings hT U G (traceToLp hT.le B)
    (traceToLp hT.le (A [])) hU hV hB ?_ t
  intro ψ
  filter_upwards [traceToLp_ae hT.le G,traceToLp_ae hT.le B,traceToLp_ae hT.le (A [])] with r h₁ h₂ h₃
  let s := projIcc 0 T hT.le r
  change _ = G s at h₁
  change _ = B s at h₂
  change _ = A [] s at h₃
  rw [h₁,h₂,h₃,hG,inner_add_left,sum_inner,testGradient_eq_sum_spatialAxis,inner_sum,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := (hA s [] (axis i) (by simp)).compLpL (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  change IsSpatialWeakDerivative (axis i) (spatialComponent i (A [] s))
    (spatialComponent i (A [axis i] s)) at hi
  rw [hi ψ,spatialTest_lineDeriv_axis_eq]
  have he := spatialAxisInsert_inner i (spatialTestL2 (coordinateTest ψ i)) (A [] s)
  apply congrArg Neg.neg
  simpa only [real_inner_comm (A [] s) (spatialAxisInsert i (spatialTestL2 (coordinateTest ψ i))),
    real_inner_comm (spatialComponent i (A [] s)) (spatialTestL2 (coordinateTest ψ i))] using he.symm

end ChaplyginBlowup.Acoustic
