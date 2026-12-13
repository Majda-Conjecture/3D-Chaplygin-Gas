import ChaplyginBlowup.SobolevTrajectory
import ChaplyginBlowup.SpatialCoefficientStrongLimit
import Mathlib.Analysis.Normed.Operator.Mul

/-! The two actual Bessel multipliers in the acoustic material-derivative
decomposition, with the manuscript's Plancherel normalisation. -/

noncomputable section

open MeasureTheory ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform

namespace ChaplyginBlowup.Sobolev

private def scaledFrequency (ξ : Space) : Space := (2 * Real.pi) • ξ
private def besselDenominator (ξ : Space) : ℝ := 1+‖scaledFrequency ξ‖^2

private theorem besselDenominator_ge_one (ξ : Space) : 1 ≤ besselDenominator ξ :=
  le_add_of_nonneg_right (sq_nonneg _)

private theorem besselDenominator_pos (ξ : Space) : 0 < besselDenominator ξ :=
  zero_lt_one.trans_le (besselDenominator_ge_one ξ)

private theorem scaledFrequency_continuous : Continuous scaledFrequency :=
  (((2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space)).continuous

private theorem besselDenominator_continuous : Continuous besselDenominator :=
  continuous_const.add (scaledFrequency_continuous.norm.pow 2)

private def timesImaginary : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ) Complex.I).restrictScalars ℝ

private theorem timesImaginary_norm_le : ‖timesImaginary‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro a
  change ‖Complex.I*a‖ ≤ 1*‖a‖
  simp

private def besselValue (ξ : Space) : ℂ →L[ℝ] ℂ :=
  (besselDenominator ξ)⁻¹ • ContinuousLinearMap.id ℝ ℂ

private def besselGradient (i : Fin 3) (ξ : Space) : ℂ →L[ℝ] ℂ :=
  (scaledFrequency ξ i / besselDenominator ξ) • timesImaginary

private def besselGradientGain (i : Fin 3) (ξ : Space) : ℂ →L[ℝ] ℂ :=
  (scaledFrequency ξ i / Real.sqrt (besselDenominator ξ)) • timesImaginary

private theorem besselValue_memLp : MemLp besselValue ∞ (volume : Measure Space) := by
  have hC : Continuous besselValue :=
    (besselDenominator_continuous.inv₀ (fun ξ => (besselDenominator_pos ξ).ne')).smul continuous_const
  apply memLp_top_of_bound hC.aestronglyMeasurable 1
  filter_upwards with ξ
  rw [besselValue,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (besselDenominator_pos ξ).le),norm_id,mul_one]
  exact inv_le_one_of_one_le₀ (besselDenominator_ge_one ξ)

private theorem scaledFrequency_abs_le_sqrt (i : Fin 3) (ξ : Space) :
    |scaledFrequency ξ i| ≤ Real.sqrt (besselDenominator ξ) := by
  rw [← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le (scaledFrequency ξ) i).trans
  rw [← Real.sqrt_sq (norm_nonneg (scaledFrequency ξ))]
  apply Real.sqrt_le_sqrt
  dsimp only [besselDenominator]
  linarith

private theorem besselGradient_memLp (i : Fin 3) : MemLp (besselGradient i) ∞ (volume : Measure Space) := by
  have hC : Continuous (besselGradient i) :=
    (((EuclideanSpace.proj i).continuous.comp scaledFrequency_continuous).div
      besselDenominator_continuous (fun ξ => (besselDenominator_pos ξ).ne')).smul continuous_const
  apply memLp_top_of_bound hC.aestronglyMeasurable 1
  filter_upwards with ξ
  rw [besselGradient,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (besselDenominator_pos ξ)]
  apply (mul_le_mul_of_nonneg_left timesImaginary_norm_le
    (div_nonneg (abs_nonneg _) (besselDenominator_pos ξ).le)).trans
  rw [mul_one,div_le_one (besselDenominator_pos ξ)]
  exact (scaledFrequency_abs_le_sqrt i ξ).trans
    (Real.sqrt_le_self_iff.2 (Or.inr (besselDenominator_ge_one ξ)))

private theorem besselGradientGain_norm_le (i : Fin 3) (ξ : Space) : ‖besselGradientGain i ξ‖ ≤ 1 := by
  have hr : 0 < Real.sqrt (besselDenominator ξ) := Real.sqrt_pos.2 (besselDenominator_pos ξ)
  rw [besselGradientGain,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left timesImaginary_norm_le (div_nonneg (abs_nonneg _) hr.le)).trans
  rw [mul_one,div_le_one hr]
  exact scaledFrequency_abs_le_sqrt i ξ

private theorem besselGradientGain_memLp (i : Fin 3) :
    MemLp (besselGradientGain i) ∞ (volume : Measure Space) := by
  have hr (ξ : Space) : 0 < Real.sqrt (besselDenominator ξ) := Real.sqrt_pos.2 (besselDenominator_pos ξ)
  have hC : Continuous (besselGradientGain i) :=
    (((EuclideanSpace.proj i).continuous.comp scaledFrequency_continuous).div
      besselDenominator_continuous.sqrt (fun ξ => (hr ξ).ne')).smul continuous_const
  exact memLp_top_of_bound hC.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (besselGradientGain_norm_le i))

/-- The actual Fourier multiplier `(1-Δ)⁻¹`. -/
def besselL2 : SpatialL2 →L[ℝ] SpatialL2 :=
  ((fourierInvCLM ℂ SpatialL2).restrictScalars ℝ).comp
    ((spatialCoefficientL2 besselValue_memLp).comp ((fourierCLM ℂ SpatialL2).restrictScalars ℝ))

/-- The actual Fourier multiplier `∂ᵢ(1-Δ)⁻¹`. -/
def besselGradientL2 (i : Fin 3) : SpatialL2 →L[ℝ] SpatialL2 :=
  ((fourierInvCLM ℂ SpatialL2).restrictScalars ℝ).comp
    ((spatialCoefficientL2 (besselGradient_memLp i)).comp ((fourierCLM ℂ SpatialL2).restrictScalars ℝ))

theorem besselL2_gain {s : ℝ} {f g : SpatialL2} (h : IsWeightedTransform s f g) :
    IsWeightedTransform (s+2) (besselL2 f) g := by
  have hF : 𝓕 (besselL2 f) = spatialCoefficientL2 besselValue_memLp (𝓕 f) := by
    exact fourier_fourierInv_eq _
  rw [IsWeightedTransform,hF]
  filter_upwards [h,spatialCoefficientL2_ae besselValue_memLp (𝓕 f)] with ξ h₁ h₂
  have hA : weight (s+2) ξ = weight s ξ * besselDenominator ξ := by
    unfold weight
    change besselDenominator ξ^((s+2)/2) = besselDenominator ξ^(s/2)*besselDenominator ξ
    rw [show (s+2)/2 = s/2+1 by ring,Real.rpow_add (besselDenominator_pos ξ),Real.rpow_one]
  rw [h₁,h₂,hA,besselValue,smul_apply,id_apply,smul_smul,mul_assoc,
    mul_inv_cancel₀ (besselDenominator_pos ξ).ne',mul_one]

theorem besselGradientL2_gain (i : Fin 3) {s : ℝ} {f g : SpatialL2}
    (h : IsWeightedTransform s f g) :
    ∃ g' : SpatialL2, IsWeightedTransform (s+1) (besselGradientL2 i f) g' ∧ ‖g'‖ ≤ ‖g‖ := by
  let A := spatialCoefficientL2 (besselGradientGain_memLp i)
  refine ⟨A g,?_,?_⟩
  · have hF : 𝓕 (besselGradientL2 i f) = spatialCoefficientL2 (besselGradient_memLp i) (𝓕 f) :=
      fourier_fourierInv_eq _
    rw [IsWeightedTransform,hF]
    filter_upwards [h,spatialCoefficientL2_ae (besselGradientGain_memLp i) g,
      spatialCoefficientL2_ae (besselGradient_memLp i) (𝓕 f)] with ξ h₁ h₂ h₃
    have hA : weight (s+1) ξ = weight s ξ * Real.sqrt (besselDenominator ξ) := by
      unfold weight
      change besselDenominator ξ^((s+1)/2) = besselDenominator ξ^(s/2)*Real.sqrt (besselDenominator ξ)
      rw [show (s+1)/2 = s/2+1/2 by ring,Real.rpow_add (besselDenominator_pos ξ),Real.sqrt_eq_rpow]
    have hq := Real.sqrt_pos.2 (besselDenominator_pos ξ)
    change A g ξ = _
    rw [show A g ξ = _ from h₂,h₃,h₁,hA,besselGradientGain,besselGradient,smul_apply,
      smul_apply,map_smul,smul_smul,smul_smul]
    congr 1
    set r := Real.sqrt (besselDenominator ξ)
    have hD : r^2 = besselDenominator ξ := Real.sq_sqrt (besselDenominator_pos ξ).le
    have hr : 0 < r := hq
    rw [← hD]
    field_simp [hr.ne'] <;> ring
  · have hnorm : ‖A‖ ≤ 1 := spatialCoefficientL2_norm_le _ zero_le_one
      (Filter.Eventually.of_forall (besselGradientGain_norm_le i))
    simpa only [one_mul] using A.le_of_opNorm_le hnorm g

end ChaplyginBlowup.Sobolev
