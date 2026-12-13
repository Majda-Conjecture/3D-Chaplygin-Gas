import ChaplyginBlowup.SpatialTranslationAverage
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Actual smooth representatives of spatial regularisations. The
pointwise bound uses the square-integrable translated kernel. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def spatialConvolution (κ : Space → ℝ) (u : Space → E) : Space → E :=
  u ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip,(volume : Measure Space)] κ

theorem spatialConvolution_smooth {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {u : Space → E} (hu : MemLp u 2 (volume : Measure Space)) :
    ContDiff ℝ ∞ (spatialConvolution κ u) :=
  hK.contDiff_convolution_right _ (hu.locallyIntegrable (by norm_num)) hκ

set_option maxHeartbeats 3200000 in
theorem spatialConvolution_norm_le {κ : Space → ℝ} (hκ : MemLp κ 2 (volume : Measure Space))
    {u : Space → E} (hu : MemLp u 2 (volume : Measure Space)) (x : Space) :
    ‖spatialConvolution κ u x‖ ≤ lpNorm κ 2 (volume : Measure Space)*
      lpNorm u 2 (volume : Measure Space) := by
  let μ : Measure Space := volume
  let k (y : Space) := κ (x-y)
  have hRef : MeasurePreserving (fun y : Space => x-y) μ μ :=
    μ.measurePreserving_sub_left x
  have hk : MemLp k 2 μ := hκ.comp_measurePreserving hRef
  have h₁ : MemLp (fun y => ‖k y‖) (ENNReal.ofReal 2) μ := by simpa using hk.norm
  have h₂ : MemLp (fun y => ‖u y‖) (ENNReal.ofReal 2) μ := by simpa using hu.norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun y => norm_nonneg (k y)) (Eventually.of_forall fun y => norm_nonneg (u y)) h₁ h₂
  change ‖∫ y, k y • u y ∂μ‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul]
  have hK : lpNorm k 2 μ = lpNorm κ 2 μ := by
    rw [← toReal_eLpNorm hk.aestronglyMeasurable,← toReal_eLpNorm hκ.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hκ.aestronglyMeasurable hRef)
  rw [← hK,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hk.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,one_div] using hH

theorem spatialConvolution_fderiv {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {u : Space → E} (hu : MemLp u 2 (volume : Measure Space)) (x e : Space) :
    fderiv ℝ (spatialConvolution κ u) x e =
      ∫ y, fderiv ℝ κ (x-y) e • u y := by
  let B := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  have hI := hu.locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hD : HasFDerivAt (u ⋆[B,volume] κ)
      ((u ⋆[B.precompR Space,volume] fderiv ℝ κ) x) x :=
    hK.hasFDerivAt_convolution_right B hI (hκ.of_le (by simp)) x
  change fderiv ℝ (u ⋆[B,volume] κ) x e = _
  rw [hD.fderiv]
  exact convolution_precompR_apply B hI (hK.fderiv ℝ) (hκ.continuous_fderiv (by simp)) x e

end ChaplyginBlowup
