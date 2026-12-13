import ChaplyginBlowup.SpacetimeShell
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The triangle inequality in L² of time for countable sums of nonnegative functions and its application to the L² norm on I × A_R. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

def timeL2 (f : ι → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ t, f t ^ 2 ∂τ)^((2 : ℝ)⁻¹)

theorem timeL2_square (f : ι → ℝ≥0∞) : (timeL2 τ f)^2 = ∫⁻ t, f t ^ 2 ∂τ := by
  simpa only [timeL2, Nat.cast_ofNat] using
    ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) (∫⁻ t, f t^2 ∂τ)

theorem timeL2_mono {f g : ι → ℝ≥0∞} (h : f ≤ᵐ[τ] g) : timeL2 τ f ≤ timeL2 τ g := by
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [h] with t ht
  exact pow_le_pow_left' ht 2

theorem timeL2_const_mul {C : ℝ≥0∞} (hC : C ≠ ∞) (f : ι → ℝ≥0∞) :
    timeL2 τ (fun t => C * f t) = C * timeL2 τ f := by
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  simp only [ENNReal.rpow_two, mul_pow, timeL2_square]
  exact lintegral_const_mul' _ _ (by finiteness)

theorem timeL2_tsum_le {κ : Type*} [Countable κ] (f : κ → ι → ℝ≥0∞)
    (hf : ∀ i, AEMeasurable (f i) τ) :
    timeL2 τ (fun t => ∑' i, f i t) ≤ ∑' i, timeL2 τ (f i) := by
  have hproduct (t : ι) : (∑' i, f i t)^2 = ∑' i, ∑' j, f i t * f j t := by
    simp only [pow_two, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hpair (i j : κ) : AEMeasurable (fun t => f i t * f j t) τ := (hf i).mul (hf j)
  have hsum (i : κ) : AEMeasurable (fun t => ∑' j, f i t * f j t) τ :=
    AEMeasurable.tsum (hpair i)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two, timeL2_square, hproduct]
  calc
    _ = ∑' i, ∑' j, ∫⁻ t, f i t * f j t ∂τ := by
      rw [lintegral_tsum hsum]
      exact tsum_congr fun i => lintegral_tsum (hpair i)
    _ ≤ ∑' i, ∑' j, timeL2 τ (f i) * timeL2 τ (f j) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.tsum_le_tsum
      intro j
      simpa only [Pi.mul_apply, ENNReal.rpow_two, one_div, timeL2] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq τ Real.HolderConjugate.two_two (hf i) (hf j)
    _ = _ := by simp only [pow_two, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

variable {E : Type*} [NormedAddCommGroup E]

def spatialShell (H : ι × Space → E) (j : ℤ) (t : ι) : ℝ≥0∞ :=
  eLpNorm (fun x => H (t,x)) 2 (volume.restrict (shell j))

theorem measurable_spatialShell [MeasurableSpace E] [BorelSpace E] {H : ι × Space → E}
    (hH : Measurable H) (j : ℤ) : Measurable (spatialShell H j) := by
  have he : spatialShell H j = fun t =>
      (∫⁻ x, (‖H (t,x)‖ₑ)^2 ∂volume.restrict (shell j))^((2 : ℝ)⁻¹) := by
    funext t
    rw [spatialShell, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  exact ((hH.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := volume.restrict (shell j))).pow_const _

theorem timeL2_spatialShell [SFinite τ] (j : ℤ) {H : ι × Space → E}
    (hH : AEStronglyMeasurable H (τ.prod volume)) :
    timeL2 τ (spatialShell H j) = shellL2 τ H j := by
  apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
  change (timeL2 τ (spatialShell H j))^(2:ℝ) = (shellL2 τ H j)^(2:ℝ)
  simp only [ENNReal.rpow_two, timeL2_square, shellL2_square τ j hH, spatialShell]

end ChaplyginBlowup.Dyadic
