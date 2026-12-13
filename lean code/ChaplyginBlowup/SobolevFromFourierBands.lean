import ChaplyginBlowup.SobolevFourierBandProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Recover a real-order Plancherel representative from the square sum of
its actual frequency bands, and bound that square sum from such a representative. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem eLpNorm_two_sq_eq_lintegral (f : Space → ℂ) (μ : Measure Space) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖^2) ∂μ := by
  have form := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (p := 2) (f := f)
    (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat,one_div] at form
  rw [form,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

private theorem norm_fourierBand_sq (j : ℕ) (u : SpatialL2) :
    ENNReal.ofReal (‖fourierBand j u‖^2) =
      ∫⁻ ξ in sobolevFrequencyBand j, ENNReal.ofReal (‖(𝓕 u) ξ‖^2) ∂(volume : Measure Space) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_def,
    eLpNorm_congr_ae (coe_fourierBand j u),eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_sobolevFrequencyBand j),
    eLpNorm_two_sq_eq_lintegral]

private theorem lintegral_weighted_fourier_sq (s : ℝ) (u : SpatialL2) :
    (∫⁻ ξ, ENNReal.ofReal (‖weight s ξ • (𝓕 u) ξ‖^2) ∂(volume : Measure Space)) =
      ∫⁻ ξ, ENNReal.ofReal (weight (2*s) ξ)*ENNReal.ofReal (‖(𝓕 u) ξ‖^2) ∂(volume : Measure Space) := by
  apply lintegral_congr
  intro ξ
  have hPos : 0 ≤ weight s ξ := Real.rpow_nonneg (by positivity) _
  rw [norm_smul,Real.norm_of_nonneg hPos,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),weight_sq]

private theorem dyadicEnergy_eq (s : ℝ) (j : ℕ) (u : SpatialL2) :
    (ENNReal.ofReal ((2:ℝ)^((2*s)*(j:ℝ)))) *
      (∫⁻ ξ in sobolevFrequencyBand j, ENNReal.ofReal (‖(𝓕 u) ξ‖^2) ∂(volume : Measure Space)) =
      ENNReal.ofReal (((2:ℝ)^(s*(j:ℝ))*‖fourierBand j u‖)^2) := by
  have exponent : (2*s)*(j:ℝ) = (s*(j:ℝ))*(2:ℝ) := by ring
  rw [← norm_fourierBand_sq,exponent,Real.rpow_mul (by norm_num),Real.rpow_ofNat,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

theorem sum_fourierBand_norm_sq_le_of_weightedTransform {s : ℝ} (hs : 0 ≤ s)
    {u g : SpatialL2} (hg : IsWeightedTransform s u g) (J : Finset ℕ) :
    (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖fourierBand j u‖)^2) ≤ ‖g‖^2 := by
  have eq : ENNReal.ofReal (‖g‖^2) =
      ∫⁻ ξ, ENNReal.ofReal (weight (2*s) ξ)*ENNReal.ofReal (‖(𝓕 u) ξ‖^2) ∂(volume : Measure Space) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_def,eLpNorm_two_sq_eq_lintegral]
    rw [← lintegral_weighted_fourier_sq]
    apply lintegral_congr_ae
    filter_upwards [hg] with ξ hξ
    rw [hξ]
  have hLower := (sobolevFrequencyBand_lintegral_bounds hs fun ξ => ENNReal.ofReal (‖(𝓕 u) ξ‖^2)).1
  simp only [dyadicEnergy_eq] at hLower
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖g‖)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),eq]
  exact (ENNReal.sum_le_tsum J).trans hLower

/-- Finite square-sum bounds of the physical Fourier bands recover an
actual weighted Fourier representative with the expected real-order norm. -/
theorem exists_weightedTransform_of_fourierBand_sum {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B)
    (u : SpatialL2)
    (bound : ∀ J : Finset ℕ, (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖fourierBand j u‖)^2) ≤ B^2) :
    ∃ g : SpatialL2, IsWeightedTransform s u g ∧ ‖g‖ ≤ (2:ℝ)^s*B := by
  let F (ξ : Space) := weight s ξ • (𝓕 u) ξ
  have summation : (∑' (j : ℕ), ENNReal.ofReal (((2:ℝ)^(s*(j:ℝ))*‖fourierBand j u‖)^2)) ≤
      ENNReal.ofReal (B^2) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro J
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (bound J)
  have integralBound : (∫⁻ ξ, ENNReal.ofReal (‖F ξ‖^2) ∂(volume : Measure Space)) ≤
      ENNReal.ofReal (((2:ℝ)^s*B)^2) := by
    dsimp only [F]
    rw [lintegral_weighted_fourier_sq]
    have high := (sobolevFrequencyBand_lintegral_bounds hs fun ξ => ENNReal.ofReal (‖(𝓕 u) ξ‖^2)).2
    simp only [dyadicEnergy_eq] at high
    refine high.trans ((mul_le_mul' le_rfl summation).trans_eq ?_)
    have sqBase : ((2:ℝ)^s)^2 = (2:ℝ)^(2*s) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
      congr 1
      norm_num [mul_comm]
    rw [mul_pow,sqBase,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  have hLp : MemLp F 2 (volume : Measure Space) := by
    refine ⟨(continuous_weight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 u)),?_⟩
    by_contra! h
    have ht : eLpNorm F 2 volume = ∞ := top_le_iff.mp h
    rw [← eLpNorm_two_sq_eq_lintegral,ht,ENNReal.top_pow (by norm_num)] at integralBound
    exact ENNReal.ofReal_ne_top (top_le_iff.mp integralBound)
  let g := hLp.toLp F
  refine ⟨g,hLp.coeFn_toLp,?_⟩
  have hOfReal : ENNReal.ofReal (‖g‖^2) ≤ ENNReal.ofReal (((2:ℝ)^s*B)^2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_toLp,eLpNorm_two_sq_eq_lintegral]
    exact integralBound
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) hB) (by decide : 2 ≠ 0)).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hOfReal)

end ChaplyginBlowup.Sobolev
