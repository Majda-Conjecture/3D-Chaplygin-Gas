import ChaplyginBlowup.SpatialCoefficientStrongLimit
import ChaplyginBlowup.SpatialCoefficientDifference
import ChaplyginBlowup.SpatialDifferenceDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Genuine first derivatives of the bounded spatial multiplication coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The directional derivative of the actual operator-valued coefficient. -/
abbrev spatialCoefficientDerivative (A : Space → K →L[ℝ] K) (e : Space) (x : Space) :=
  fderiv ℝ A x e

private def coefficientQuotient (A : Space → K →L[ℝ] K) (e : Space) (h : ℝ) (x : Space) :=
  h⁻¹ • (A (h • e + x) - A x)

theorem memLp_spatialCoefficientDerivative {A : Space → K →L[ℝ] K} (hA : ContDiff ℝ 1 A)
    {D : ℝ} (hD : ∀ x, ‖fderiv ℝ A x‖ ≤ D) (e : Space) :
    MemLp (spatialCoefficientDerivative A e) ∞ (volume : Measure Space) := by
  have hm : Continuous (spatialCoefficientDerivative A e) :=
    (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  exact memLp_top_of_bound hm.aestronglyMeasurable (D * ‖e‖)
    (Eventually.of_forall fun x => ((fderiv ℝ A x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)))

private theorem coefficientQuotient_bound {A : Space → K →L[ℝ] K} (hA : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hBd : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (e : Space) (h : ℝ) (x : Space) : ‖coefficientQuotient A e h x‖ ≤ D * ‖e‖ := by
  by_cases hh : h = 0
  · simp only [hh,coefficientQuotient,inv_zero,zero_smul,norm_zero]
    positivity
  have hDiff : Differentiable ℝ A := hA.differentiable (by simp)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := (univ : Set Space)) (fun z _ => hDiff z) (fun z _ => hBd z)
    convex_univ (mem_univ x) (mem_univ (h • e + x))
  rw [add_sub_cancel_right,norm_smul] at H
  dsimp only [coefficientQuotient]
  calc
    _ = ‖h⁻¹‖ * ‖A (h • e + x) - A x‖ := norm_smul _ _
    _ ≤ ‖h⁻¹‖ * (D * (‖h‖ * ‖e‖)) := mul_le_mul_of_nonneg_left H (norm_nonneg _)
    _ = _ := by
      rw [norm_inv,Real.norm_eq_abs]
      field_simp [abs_ne_zero.mpr hh]

private theorem coefficientQuotient_tendsto {A : Space → K →L[ℝ] K}
    (hA : ContDiff ℝ 1 A) (e x : Space) :
    Tendsto (fun n => coefficientQuotient A e (differenceStep n) x) atTop
      (𝓝 (spatialCoefficientDerivative A e x)) := by
  have hi : HasDerivAt (fun h : ℝ => h • e + x) e 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).add_const x)
  have hA' : DifferentiableAt ℝ A ((0 : ℝ) • e + x) := (hA.differentiable (by simp)).differentiableAt
  have hd : HasDerivAt (fun h : ℝ => A (h • e + x)) (spatialCoefficientDerivative A e x) 0 := by
    simpa only [zero_smul,zero_add,Function.comp_def] using hA'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  have hSeq : Tendsto differenceStep atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n =>
      (differenceStep_pos n).ne'⟩
  have h : Tendsto (fun h : ℝ => coefficientQuotient A e h x) (𝓝[≠] 0)
      (𝓝 (spatialCoefficientDerivative A e x)) := by
    simpa only [zero_add,zero_smul,coefficientQuotient] using hd.tendsto_slope_zero
  exact h.comp hSeq

private theorem memLp_coefficientQuotient {A : Space → K →L[ℝ] K} (hA : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hBd : ∀ x, ‖fderiv ℝ A x‖ ≤ D) (e : Space) (h : ℝ) :
    MemLp (coefficientQuotient A e h) ∞ (volume : Measure Space) := by
  have hm : Continuous (coefficientQuotient A e h) := by
    change Continuous (fun x : Space => h⁻¹ • (A (h • e + x) - A x))
    exact (continuous_const : Continuous fun _ : Space => h⁻¹).smul
      ((hA.continuous.comp (continuous_const.add continuous_id)).sub hA.continuous)
  exact memLp_top_of_bound hm.aestronglyMeasurable (D * ‖e‖)
    (Eventually.of_forall (coefficientQuotient_bound hA hD hBd e h))

/-- Commutator of a finite spatial difference with pointwise multiplication. -/
def spatialDifferenceCommutator (e : Space) (h : ℝ) (A : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : HilbertSpatialL2 K) :=
  spatialDifference e h (A u) - A (spatialDifference e h u)

set_option maxHeartbeats 1800000 in
private theorem spatialDifferenceCommutator_eq {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (e : Space) (h : ℝ)
    (hQ : MemLp (coefficientQuotient A e h) ∞ (volume : Measure Space)) (u : HilbertSpatialL2 K) :
    spatialDifferenceCommutator e h (spatialCoefficientL2 hA) u =
      spatialCoefficientL2 hQ (translateSpatialL2 (h • e) u) := by
  let L := translateSpatialL2 (E := K) (h • e)
  let P := spatialCoefficientL2 hA
  let Q := spatialCoefficientL2 hQ
  change h⁻¹ • (L (P u) - P u) - P (h⁻¹ • (L u - u)) = Q (L u)
  rw [map_smul,map_sub,← smul_sub,show L (P u) - P u - (P (L u) - P u) = L (P u) - P (L u) by abel]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul h⁻¹ (L (P u) - P (L u)), Lp.coeFn_sub (L (P u)) (P (L u)),
    translateSpatialL2_ae (h • e) (P u), translateSpatialL2_ae (h • e) u,
    spatialCoefficientL2_ae hA (L u), spatialCoefficientL2_ae hQ (L u),
    (measurePreserving_add_left (volume : Measure Space) (h • e)).quasiMeasurePreserving.ae
      (spatialCoefficientL2_ae hA u)] with x hs hd hlt hl hp hq ha
  change L (P u) x = P u (h • e + x) at hlt
  change L u x = u (h • e + x) at hl
  change P u (h • e + x) = A (h • e + x) (u (h • e + x)) at ha
  change Q (L u) x = coefficientQuotient A e h x (L u x) at hq
  change (h⁻¹ • (L (P u) - P (L u))) x = h⁻¹ • (L (P u) - P (L u)) x at hs
  change (L (P u) - P (L u)) x = L (P u) x - P (L u) x at hd
  change P (L u) x = A x (L u x) at hp
  rw [hs,hd,hq,hlt,ha,hp,← hl]
  simp only [coefficientQuotient,smul_apply,sub_apply]

theorem spatialDifferenceCommutator_norm_le {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hC : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hBd : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (e : Space) (h : ℝ) (u : HilbertSpatialL2 K) :
    ‖spatialDifferenceCommutator e h (spatialCoefficientL2 hA) u‖ ≤ (D * ‖e‖) * ‖u‖ := by
  let hQ := memLp_coefficientQuotient hC hD hBd e h
  rw [spatialDifferenceCommutator_eq hA e h hQ u, ← (translateSpatialL2 (h • e)).norm_map u]
  exact (spatialCoefficientL2 hQ).le_of_opNorm_le
    (spatialCoefficientL2_norm_le hQ (by positivity)
      (Eventually.of_forall (coefficientQuotient_bound hC hD hBd e h))) _

set_option maxHeartbeats 3200000 in
/-- The exact commutator converges strongly to multiplication by the
directional derivative, despite the shifting of its input. -/
theorem spatialDifferenceCommutator_tendsto {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hC : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hBd : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (e : Space) (u : HilbertSpatialL2 K) :
    Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) (spatialCoefficientL2 hA) u) atTop
      (𝓝 (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hC hBd e) u)) := by
  let hQ (n : ℕ) := memLp_coefficientQuotient hC hD hBd e (differenceStep n)
  let Q (n : ℕ) := spatialCoefficientL2 (hQ n)
  let v (n : ℕ) := translateSpatialL2 (differenceStep n • e) u
  have hQn (n : ℕ) : ‖Q n‖ ≤ D * ‖e‖ := spatialCoefficientL2_norm_le (hQ n)
    (by positivity) (Eventually.of_forall (coefficientQuotient_bound hC hD hBd e (differenceStep n)))
  have hQlim : Tendsto (fun n => Q n u) atTop
      (𝓝 (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hC hBd e) u)) :=
    tendsto_spatialCoefficientL2_of_ae hQ (memLp_spatialCoefficientDerivative hC hBd e)
    (show 0 ≤ D * ‖e‖ by positivity)
    (fun n => Eventually.of_forall (coefficientQuotient_bound hC hD hBd e (differenceStep n)))
    (Eventually.of_forall fun x => ((fderiv ℝ A x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hBd x) (norm_nonneg _)))
    (Eventually.of_forall (coefficientQuotient_tendsto hC e)) u
  have hv : Tendsto v atTop (𝓝 u) := by
    have hx : Tendsto (fun n => differenceStep n • e) atTop (𝓝 (0 : Space)) := by
      have hs : Tendsto differenceStep atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_smul] using hs.smul_const e
    simpa only [v,translateSpatialL2_zero,Function.comp_def] using ((continuous_translateSpatialL2 u).tendsto 0).comp hx
  have hErr : Tendsto (fun n => Q n (v n) - Q n u) atTop (𝓝 (0 : HilbertSpatialL2 K)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (g := fun n => (D * ‖e‖) * ‖v n - u‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [← map_sub]
      exact (Q n).le_of_opNorm_le (hQn n) _
    · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul (D * ‖e‖)
  have hFinal := hErr.add hQlim
  simp only [sub_add_cancel, zero_add] at hFinal
  exact hFinal.congr' (Eventually.of_forall fun n =>
    (spatialDifferenceCommutator_eq hA e (differenceStep n) (hQ n) u).symm)

end ChaplyginBlowup
