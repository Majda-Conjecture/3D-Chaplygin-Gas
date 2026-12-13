import ChaplyginBlowup.SpatialMollifierClosedAnnularSource
import ChaplyginBlowup.WeakCanonicalPotential
import ChaplyginBlowup.SpatialTestMollifier

/-! Pure spatial convolution of a cutoff acoustic potential preserves
the actual homogeneous Sobolev relation and its normalization. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Newtonian ChaplyginBlowup.Dyadic

private theorem weakDerivative_of_potentialOf
    (g : gradientSpace (volume : Measure Space)) (p : ScalarL2)
    (hp : (p : Space → ℝ) =ᵐ[volume] Helmholtz.potentialOf g) (i : Fin 3) :
    IsSpatialWeakDerivative (axis i) p (spatialComponent i g.val) := by
  intro φ
  rw [spatialTest_lineDeriv_axis_eq]
  have hL : ⟪spatialComponent i g.val,spatialTestL2 φ⟫ = ∫ x, ⟪g.val x,axis i⟫ * φ x :=
    spatialComponent_inner_test i g.val φ
  have hR : ⟪p,spatialTestL2 (coordinateTest φ i)⟫ =
      ∫ x, Helmholtz.potentialOf g x * fderiv ℝ φ x (axis i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp,spatialTestL2_ae (coordinateTest φ i)] with x hx hφ
    rw [hφ,Real.inner_apply,hx]
    rfl
  rw [hL,hR,weak_gradient (k := 1) (by simp) (potentialOf_mem g) φ (axis i),neg_neg]

/-- The same mollified cutoff potential has its true normalized homogeneous
representative and gradient on almost every original time slice. -/
theorem Variables.Sobolev.spatiallyMollify_of_memLp_potential
    {τ : Measure ℝ} [SFinite τ] {U : Variables ℝ} (hU : U.Sobolev τ)
    (hP : ∀ᵐ t ∂τ, MemLp (fun x => U.potential (t,x)) 2 volume) (n : ℕ) :
    (⟨spatiallyMollify n U.p,spatiallyMollify n U.q,spatiallyMollify n U.potential⟩ : Variables ℝ).Sobolev τ := by
  refine ⟨aestronglyMeasurable_spatiallyMollify n hU.p_meas,
    aestronglyMeasurable_spatiallyMollify n hU.q_meas,
    aestronglyMeasurable_spatiallyMollify n hU.potential_meas,?_⟩
  filter_upwards [hU.slices,hP] with t ht hm
  obtain ⟨g,hq,hp⟩ := ht
  let p := hm.toLp (fun x => U.potential (t,x))
  let D (i : Fin 3) := spatialMollifier n (spatialComponent i g.val)
  have hD (i : Fin 3) : IsSpatialWeakDerivative (axis i) (spatialMollifier n p) (D i) := by
    have hw := weakDerivative_of_potentialOf g p (hm.coeFn_toLp.trans hp) i
    change IsSpatialWeakDerivative (axis i) (spatialMollifier n p)
      (spatialMollifier n (spatialComponent i g.val))
    rw [← spatialMollifierDerivative_eq_of_weakDerivative n hw]
    exact spatialMollifier_hasWeakDerivative n (axis i) p
  obtain ⟨G,hG,hPot⟩ := canonicalPotential_of_spatialWeakDerivatives _ D hD
  have hQ (i : Fin 3) : spatialComponent i (spatialMollifier n g.val) = D i :=
    spatialMollifier_map_commuting_translation n (spatialComponent i)
      (fun d u => (spatialTranslate_compLpL_eq (EuclideanSpace.proj i) d u).symm) g.val
  have hA : (fun x => spatiallyMollify n U.q (t,x)) =ᵐ[volume] (spatialMollifier n g.val : Space → Space) := by
    filter_upwards [spatialMollifier_ae_spatialConvolution n g.val] with x hx
    rw [hx]
    apply integral_congr_ae
    exact hq.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy
  have hB : (fun x => spatiallyMollify n U.potential (t,x)) =ᵐ[volume] (spatialMollifier n p : Space → ℝ) := by
    filter_upwards [spatialMollifier_ae_spatialConvolution n p] with x hx
    rw [hx]
    apply integral_congr_ae
    exact hm.coeFn_toLp.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy.symm
  refine ⟨G,?_,hB.trans hPot.symm⟩
  have hC (i : Fin 3) : ∀ᵐ x ∂volume, D i x = spatialMollifier n g.val x i := by
    rw [← hQ i]
    exact spatialComponent_ae i (spatialMollifier n g.val)
  filter_upwards [hA,hG,ae_all_iff.mpr hC] with x hAx hGx hCx
  rw [hAx,hGx]
  ext i
  exact (hCx i).symm

end ChaplyginBlowup.Acoustic
