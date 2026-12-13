import ChaplyginBlowup.SpatialSmoothL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder

/-! The existing Hilbert-space mollifier agrees with the actual pointwise
spatial convolution. This gives bounded smooth coefficients for the
quadratic approximations of the Chaplygin system. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Convolution

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 11000000 in
theorem spatialTranslationAverage_ae_spatialConvolution {k : Space → ℝ}
    (hs : ContDiff ℝ ∞ k) (hK : HasCompactSupport k) (u : HilbertSpatialL2 E) :
    (spatialTranslationAverage k hs.continuous hK u : Space → E) =ᵐ[volume]
      spatialConvolution (fun x => k (-x)) u := by
  let μ : Measure Space := volume
  let κ (x : Space) := k (-x)
  have hk : Continuous k := hs.continuous
  have hκ : ContDiff ℝ ∞ κ := hs.comp contDiff_id.neg
  have hκK : HasCompactSupport κ := hK.comp_homeomorph (Homeomorph.neg Space)
  let B := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  let J := spatialTranslationAverage (K := E) k hk hK
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (J u)).locallyIntegrable (by norm_num))
    (spatialConvolution_smooth hκ hκK (Lp.memLp u)).continuous.locallyIntegrable
  intro φ hφ hφK
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφK
  let p := hφ₂.toLp φ
  let L := B.lpPairing μ 2 2 p
  have hTest (w : HilbertSpatialL2 E) : L w = ∫ x, φ x • w x ∂μ := by
    rw [show L = B.lpPairing μ 2 2 p from rfl,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hφ₂.coeFn_toLp] with x hx
    change p x = φ x at hx
    change p x • w x = φ x • w x
    rw [hx]
  have hU : Integrable (fun y => k y • translateSpatialL2 y u) μ :=
    (hk.smul (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport hK.smul_right
  let F (a : Space × Space) := k a.1 • (φ a.2 • u (a.1+a.2))
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) :=
    ((hk.comp continuous_fst).stronglyMeasurable.smul
      ((hφ.continuous.comp continuous_snd).stronglyMeasurable.smul
        ((Lp.stronglyMeasurable u).comp_measurable (measurable_fst.add measurable_snd)))).aestronglyMeasurable
  let F₁ (y : Space) := B.holder 1 p (translateSpatialL2 y u)
  have hL1 (y : Space) : (F₁ y : Space → E) =ᵐ[μ] fun x => φ x • u (y+x) := by
    filter_upwards [B.coeFn_holder (r := 1) p (translateSpatialL2 y u),
      hφ₂.coeFn_toLp,translateSpatialL2_ae y u] with x hx hφx hux
    change F₁ y x = p x • translateSpatialL2 y u x at hx
    change p x = φ x at hφx
    rw [hx,hφx,hux]
  have hNorm (y : Space) : (∫ x, ‖F (y,x)‖ ∂μ) ≤ ‖k y‖*(‖B‖*‖p‖*‖u‖) := by
    have he : (∫ x, ‖F (y,x)‖ ∂μ) = ‖k y‖ * ‖F₁ y‖ := by
      rw [L1.norm_eq_integral_norm,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hL1 y] with x hx
      change ‖k y • (φ x • u (y+x))‖ = ‖k y‖*‖F₁ y x‖
      rw [hx,norm_smul]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := B.norm_holder_apply_apply_le (r := 1) p (translateSpatialL2 y u)
    rw [(translateSpatialL2 y).norm_map] at h
    exact h
  have hF : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff hFmeas).2
    refine ⟨Eventually.of_forall fun y => ?_,?_⟩
    · exact ((L1.integrable_coeFn (F₁ y)).congr (hL1 y)).smul (k y)
    · refine ((hk.integrable_of_hasCompactSupport hK).norm.mul_const (‖B‖*‖p‖*‖u‖)).mono'
        hFmeas.norm.integral_prod_right' ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hNorm y
  change (∫ x, φ x • J u x ∂μ) = ∫ x, φ x • spatialConvolution κ u x ∂μ
  rw [← hTest,show J u = ∫ y, k y • translateSpatialL2 y u ∂μ from rfl,
    ← L.integral_comp_comm hU]
  calc
    _ = ∫ y, ∫ x, F (y,x) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [map_smul,hTest,← integral_smul]
      apply integral_congr_ae
      filter_upwards [translateSpatialL2_ae y u] with x hx
      rw [hx]
    _ = ∫ a, F a ∂μ.prod μ := (integral_prod F hF).symm
    _ = ∫ x, ∫ y, F (y,x) ∂μ ∂μ := integral_prod_symm F hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have he (y : Space) : F (y,x) = φ x • (κ (x-(y+x)) • u (y+x)) := by
        rw [show x-(y+x) = -y by abel]
        change k y • (φ x • u (y+x)) = φ x • (k (-(-y)) • u (y+x))
        rw [neg_neg]
        exact smul_comm (k y) (φ x) _
      simp_rw [he,integral_smul]
      rw [MeasureTheory.integral_add_right_eq_self (fun y : Space => κ (x-y) • u y) x] <;> rfl

theorem spatialMollifier_ae_spatialConvolution (n : ℕ) (u : HilbertSpatialL2 E) :
    (spatialMollifier n u : Space → E) =ᵐ[volume] spatialConvolution (spatialSmoothingKernel n) u := by
  simpa only [spatialMollifier,spatialSmoothingKernel_even] using
    spatialTranslationAverage_ae_spatialConvolution (spatialSmoothingKernel_smooth n)
      (spatialSmoothingKernel_compact n) u

theorem spatialMollifier_ae_norm_le (n : ℕ) (u : HilbertSpatialL2 E) :
    ∀ᵐ x ∂(volume : Measure Space),
      ‖spatialMollifier n u x‖ ≤ lpNorm (spatialSmoothingKernel n) 2 (volume : Measure Space)*‖u‖ := by
  have hk : MemLp (spatialSmoothingKernel n) 2 (volume : Measure Space) :=
    (spatialSmoothingKernel_smooth n).continuous.memLp_of_hasCompactSupport (spatialSmoothingKernel_compact n)
  filter_upwards [spatialMollifier_ae_spatialConvolution n u] with x hx
  rw [hx,Lp.norm_def,toReal_eLpNorm (Lp.aestronglyMeasurable u)]
  exact spatialConvolution_norm_le hk (Lp.memLp u) x

end ChaplyginBlowup
