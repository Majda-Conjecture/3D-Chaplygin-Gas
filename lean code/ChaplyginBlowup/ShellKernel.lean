import ChaplyginBlowup.NewtonianKernel
import ChaplyginBlowup.DyadicShell
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Estimate the Newtonian kernel by direct integration over nonadjacent spherical shells. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

theorem shell_volume (j : ℤ) : volume (shell j) ≤
    ENNReal.ofReal (2*radius j)^3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  calc
    _ ≤ volume (ball (0 : Space) (radius (j+1))) := measure_mono fun x hx => by
      rw [Metric.mem_ball,dist_zero_right]
      exact hx.2
    _ = _ := by rw [EuclideanSpace.volume_ball_fin_three,radius_succ]

private theorem shell_finite (j : ℤ) : volume (shell j) < ∞ :=
  (shell_volume j).trans_lt (by finiteness)

def farBound (i j : ℤ) : ℝ := 8 / (Real.pi * (max (radius i) (radius j))^3)

private theorem farBound_nonneg (i j : ℤ) : 0 ≤ farBound i j := by
  have h : 0 < max (radius i) (radius j) := (radius_pos i).trans_le (le_max_left _ _)
  unfold farBound
  positivity

private theorem far_hessian {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {x y : Space}
    (hx : x ∈ shell j) (hy : y ∈ shell i) :
    ‖fderiv ℝ (gradient Newtonian.potential) (x-y)‖ ≤ farBound i j := by
  have hmono : Monotone radius := fun _ _ h => zpow_le_zpow_right₀ (by norm_num) h
  let R := max (radius i) (radius j)
  have hR : 0 < R := (radius_pos i).trans_le (le_max_left _ _)
  have hd : R/2 ≤ ‖x-y‖ := by
    rcases hsep with h | h
    · simpa only [R, max_eq_right (hmono (by omega : i ≤ j))] using shell_distance h hx hy
    · simpa only [R, max_eq_left (hmono (by omega : j ≤ i)), norm_sub_rev y x] using shell_distance h hy hx
  have hp : 0 < ‖x-y‖ := (half_pos hR).trans_le hd
  calc
    _ ≤ 1 / (Real.pi * ‖x-y‖^3) := Newtonian.hessian_bound (norm_pos_iff.mp hp)
    _ ≤ 1 / (Real.pi * (R/2)^3) := by gcongr
    _ = _ := by
      change _ = 8 / (Real.pi * R^3)
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

def shellIntegral (i : ℤ) (H : Space → Space) (x : Space) : Space :=
  ∫ y in shell i, fderiv ℝ (gradient Newtonian.potential) (x-y) (H y)

private theorem inner_bound {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {x : Space} (hx : x ∈ shell j)
    (H : Space → Space) :
    ‖shellIntegral i H x‖ₑ ≤ ENNReal.ofReal (farBound i j) * ∫⁻ y in shell i, ‖H y‖ₑ := by
  calc
    _ ≤ ∫⁻ y in shell i, ‖fderiv ℝ (gradient Newtonian.potential) (x-y) (H y)‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y in shell i, ENNReal.ofReal (farBound i j) * ‖H y‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (shell_measurable i)] with y hy
      have h := ((fderiv ℝ (gradient Newtonian.potential) (x-y)).le_opNorm (H y)).trans
        (mul_le_mul_of_nonneg_right (far_hessian hsep hx hy) (norm_nonneg _))
      simpa only [ENNReal.ofReal_mul (farBound_nonneg i j), ofReal_norm] using ENNReal.ofReal_le_ofReal h
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The convolution integrand is integrable when the input and output annuli are nonadjacent. -/
theorem shell_integrable {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {x : Space} (hx : x ∈ shell j)
    {H : Space → Space} (hH : MemLp H 2 volume) :
    IntegrableOn (fun y => fderiv ℝ (gradient Newtonian.potential) (x-y) (H y)) (shell i) := by
  let : IsFiniteMeasure (volume.restrict (shell i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact shell_finite i⟩
  have hi : IntegrableOn H (shell i) :=
    (memLp_one_iff_integrable.mp ((hH.restrict (s := shell i)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)))
  have hc : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun y : Space => fderiv ℝ (gradient Newtonian.potential) (x-y)) :=
    (measurable_fderiv ℝ _).comp (measurable_const.sub measurable_id)
  apply (hi.norm.const_mul (farBound i j)).mono' (hc.comp_aestronglyMeasurable
    (hm.stronglyMeasurable.aestronglyMeasurable.prodMk hi.1))
  filter_upwards [ae_restrict_mem (shell_measurable i)] with y hy
  exact ((fderiv ℝ (gradient Newtonian.potential) (x-y)).le_opNorm (H y)).trans
    (mul_le_mul_of_nonneg_right (far_hessian hsep hx hy) (norm_nonneg _))

/-- The L² estimate contains the square root of each annular volume divided by the cube of the larger radius. -/
theorem off_diagonal {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {H : Space → Space}
    (hH : AEStronglyMeasurable H volume) :
    eLpNorm (shellIntegral i H) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal (farBound i j) * volume (shell j) ^ (1/2:ℝ) *
        volume (shell i) ^ (1/2:ℝ) * eLpNorm H 2 (volume.restrict (shell i)) := by
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (hH.restrict (s := shell i))
  rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at hi
  norm_num at hi
  have hpt := eLpNorm_le_of_ae_enorm_bound (p := 2) (μ := volume.restrict (shell j))
    ((ae_restrict_mem (shell_measurable j)).mono fun x hx => inner_bound hsep hx H)
  rw [Measure.restrict_apply_univ] at hpt
  norm_num only [ENNReal.toReal_ofNat, smul_eq_mul] at hpt
  calc
    _ ≤ _ := hpt
    _ ≤ (ENNReal.ofReal (farBound i j) * (eLpNorm H 2 (volume.restrict (shell i)) *
        volume (shell i) ^ (1/2:ℝ))) * volume (shell j) ^ (1/2:ℝ) := by
      simpa only [one_div] using mul_le_mul_left (mul_le_mul_right hi _) _
    _ = _ := by ac_rfl

end ChaplyginBlowup.Dyadic
