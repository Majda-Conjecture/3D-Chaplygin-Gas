import ChaplyginBlowup.SobolevFrequencyBands
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Fourier restriction to the physical dyadic bands. This is the
high and low output-frequency estimate for a single Taylor summand. -/

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem fourierBand_memLp (j : ℕ) (u : SpatialL2) :
    MemLp ((sobolevFrequencyBand j).indicator ((𝓕 u : SpatialL2) : Space → ℂ)) 2 (volume : Measure Space) :=
  (Lp.memLp (𝓕 u)).indicator (measurableSet_sobolevFrequencyBand j)

/-- The actual Fourier transform restricted to one frequency band. -/
def fourierBand (j : ℕ) (u : SpatialL2) : SpatialL2 :=
  (fourierBand_memLp j u).toLp ((sobolevFrequencyBand j).indicator ((𝓕 u : SpatialL2) : Space → ℂ))

theorem coe_fourierBand (j : ℕ) (u : SpatialL2) :
    (fourierBand j u : Space → ℂ) =ᵐ[volume]
      (sobolevFrequencyBand j).indicator ((𝓕 u : SpatialL2) : Space → ℂ) :=
  (fourierBand_memLp j u).coeFn_toLp

theorem norm_fourierBand_le (j : ℕ) (u : SpatialL2) : ‖fourierBand j u‖ ≤ ‖u‖ := by
  rw [← MeasureTheory.Lp.norm_fourier_eq u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coe_fourierBand j u] with ξ hξ
  rw [hξ]
  by_cases h : ξ ∈ sobolevFrequencyBand j
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

/-- A nonnegative Sobolev order gives the high-frequency gain on this band. -/
theorem norm_fourierBand_le_of_weightedTransform {s : ℝ} (hs : 0 ≤ s) (j : ℕ)
    {u g : SpatialL2} (hg : IsWeightedTransform s u g) :
    ‖fourierBand j u‖ ≤ (2:ℝ)^(-s*(j:ℝ))*‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_fourierBand j u,hg] with ξ hξ hEq
  rw [hξ]
  by_cases h : ξ ∈ sobolevFrequencyBand j
  · have hLower := (weight_bounds_on_sobolevFrequencyBand hs h).1
    have hPos : 0 < (2:ℝ)^(s*(j:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have he : -s*(j:ℝ) = -(s*(j:ℝ)) := neg_mul s (j:ℝ)
    rw [indicator_of_mem h,hEq,norm_smul,Real.norm_of_nonneg (hPos.le.trans hLower),he,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_inv_mul,le_div_iff₀ hPos]
    exact (mul_le_mul_of_nonneg_left hLower (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [indicator_of_notMem h,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)

theorem fourierBand_add (j : ℕ) (u v : SpatialL2) :
    fourierBand j (u+v) = fourierBand j u+fourierBand j v := by
  apply Lp.ext
  filter_upwards [coe_fourierBand j (u+v),coe_fourierBand j u,coe_fourierBand j v,
    Lp.coeFn_add (fourierBand j u) (fourierBand j v),
    Lp.coeFn_add (𝓕 u : SpatialL2) (𝓕 v : SpatialL2)] with ξ hUV hu hv hSum hFreqSum
  rw [hUV,hSum,Pi.add_apply,hu,hv]
  by_cases h : ξ ∈ sobolevFrequencyBand j
  · simpa only [indicator_of_mem h,Pi.add_apply,show (𝓕 (u+v) : SpatialL2) = (𝓕 u : SpatialL2)+𝓕 v from
      (Lp.fourierTransformₗᵢ Space ℂ).map_add u v] using hFreqSum
  · simp only [indicator_of_notMem h,add_zero]

end ChaplyginBlowup.Sobolev
