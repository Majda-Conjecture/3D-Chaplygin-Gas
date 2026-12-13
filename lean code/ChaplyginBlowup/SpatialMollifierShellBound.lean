import ChaplyginBlowup.SpatialMollifierShellGeometry
import ChaplyginBlowup.SpatialMollifierRepresentative
import ChaplyginBlowup.ShellTimeWindow

/-! The actual pure spatial convolution obeys the same summable column
bound between aperture shells. The time slice is unchanged. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem spatialConvolution_eq_shell_integral (n : ℕ) {i : ℤ} (u : HilbertSpatialL2 E)
    (h : ∀ᵐ x ∂volume, x ∉ shell i → u x = 0) (x : Space) :
    spatialConvolution (spatialSmoothingKernel n) u x =
      ∫ y in shell i, spatialSmoothingKernel n (x-y) • u y := by
  change (∫ y, spatialSmoothingKernel n (x-y) • u y) = _
  rw [← integral_indicator (shell_measurable i)]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  by_cases hmem : y ∈ shell i
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem,hy hmem,smul_zero]

private theorem spatialMollifier_far_shell (n : ℕ) {i j : ℤ} (hgap : i+2 ≤ j ∨ j+2 ≤ i)
    (u : HilbertSpatialL2 E) (h : ∀ᵐ x ∂volume, x ∉ shell i → u x = 0) :
    eLpNorm (spatialMollifier n u : Space → E) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal (spatialSmoothingFarConstant*(Real.sqrt (sizeRatio i j))^3) *
        eLpNorm (u : Space → E) 2 (volume.restrict (shell i)) := by
  let μ : Measure Space := volume
  let μi := μ.restrict (shell i)
  let μj := μ.restrict (shell j)
  let B := ENNReal.ofReal (8*spatialKernelHeight / (max (radius i) (radius j))^3)
  let F := spatialConvolution (spatialSmoothingKernel n) (u : Space → E)
  let C := ENNReal.ofReal (spatialSmoothingFarConstant*(Real.sqrt (sizeRatio i j))^3)
  change eLpNorm _ 2 μj ≤ C * eLpNorm _ 2 μi
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (spatialMollifier_ae_spatialConvolution n u))]
  have hPoint (x : Space) (hx : x ∈ shell j) : ‖F x‖ₑ ≤ B * ∫⁻ y, ‖u y‖ₑ ∂μi := by
    change ‖spatialConvolution (spatialSmoothingKernel n) u x‖ₑ ≤ _
    rw [spatialConvolution_eq_shell_integral n u h x]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) (shell_measurable i)] with y hy
    rw [enorm_smul,Real.enorm_of_nonneg (spatialSmoothingKernel_nonneg n (x-y))]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (spatialSmoothingKernel_le_of_separated_shells n hgap hx hy)) _
  have hi : μi univ = μ (shell i) := Measure.restrict_apply_univ _
  have hj : μj univ = μ (shell j) := Measure.restrict_apply_univ _
  let S := ∫⁻ y, ‖u y‖ₑ^2 ∂μi
  have hCS : (∫⁻ y, ‖u y‖ₑ ∂μi)^2 ≤ μi univ * S :=
    lintegral_square_le_mass μi (Lp.aestronglyMeasurable u).restrict.enorm
  have hp : ∀ᵐ x ∂μj, ‖F x‖ₑ^2 ≤ (B^2*μi univ)*S := by
    filter_upwards [ae_restrict_mem (μ := μ) (shell_measurable j)] with x hx
    calc
      _ ≤ (B * ∫⁻ y, ‖u y‖ₑ ∂μi)^2 := pow_le_pow_left' (hPoint x hx) 2
      _ ≤ _ := by rw [mul_pow,mul_assoc]; exact mul_le_mul_right hCS _
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two,mul_pow,l2_square_integral]
  change (∫⁻ x, ‖F x‖ₑ^2 ∂μj) ≤ C^2*S
  calc
    _ ≤ ∫⁻ _ : Space, (B^2*μi univ)*S ∂μj := lintegral_mono_ae hp
    _ = ((B^2*μ (shell i))*μ (shell j))*S := by rw [lintegral_const,hi,hj]; ac_rfl
    _ ≤ C^2*S := mul_le_mul_left (spatial_smoothing_shell_volume_cost i j) _

def spatialSmoothingColumnConstant : ℝ := max 8 spatialSmoothingFarConstant

theorem spatialSmoothingColumnConstant_nonneg : 0 ≤ spatialSmoothingColumnConstant :=
  (by norm_num : (0:ℝ) ≤ 8).trans (le_max_left ..)

/-- Each pure spatial convolution block has uniform decay in the ratio of the
two dyadic radii. The bound uses a single actual input shell. -/
theorem spatialMollifier_shellL2_le (n : ℕ) (i j : ℤ) (u : HilbertSpatialL2 E)
    (h : ∀ᵐ x ∂volume, x ∉ shell i → u x = 0) :
    eLpNorm (spatialMollifier n u : Space → E) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal (spatialSmoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3) *
        eLpNorm (u : Space → E) 2 (volume.restrict (shell i)) := by
  by_cases hgap : i+2 ≤ j ∨ j+2 ≤ i
  · exact (spatialMollifier_far_shell n hgap u h).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Real.sqrt_nonneg _) _))) _)
  · have hu : eLpNorm (u : Space → E) 2 volume =
        eLpNorm (u : Space → E) 2 (volume.restrict (shell i)) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict (shell_measurable i)]
      apply eLpNorm_congr_ae
      filter_upwards [h] with x hx
      by_cases hmem : x ∈ shell i
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem,hx hmem]
    have hn : ‖spatialMollifier n u‖ ≤ ‖u‖ := by
      exact ((spatialMollifier n).le_opNorm u).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (spatialMollifier_norm_le n) (norm_nonneg u))
    have hc : 1 ≤ spatialSmoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3 :=
      (near_ratio hgap).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Real.sqrt_nonneg _) _))
    calc
      _ ≤ eLpNorm (spatialMollifier n u : Space → E) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (u : Space → E) 2 volume := by
        rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hn
      _ = 1*eLpNorm (u : Space → E) 2 (volume.restrict (shell i)) := by rw [hu,one_mul]
      _ ≤ _ := mul_le_mul_left (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc) _

end ChaplyginBlowup.Dyadic
