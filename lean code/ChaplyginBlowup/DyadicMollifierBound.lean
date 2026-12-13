import ChaplyginBlowup.ShellTimeWindow
import ChaplyginBlowup.DyadicSmoothingGeometry

/-! Estimate spacetime mollification on a single input annulus. For nonadjacent annuli the decay is the 3/2 power of the ratio of the smaller radius to the larger one. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace ChaplyginBlowup.Dyadic
open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mollify_piece_window (n : ℕ) {i j : ℤ} (hs : i+2 ≤ j ∨ j+2 ≤ i)
    (u : SpaceTime → E) {z : SpaceTime} (hz : z.2 ∈ shell j) :
    ‖mollify (smoothingKernel n) (shellPiece i u) z‖ₑ ≤
      ENNReal.ofReal (farHeight i j/smoothingRadius n) *
        ∫⁻ w in timeWindow z.1 (smoothingRadius n), ‖u w‖ₑ ∂shellMeasure i := by
  let r := smoothingRadius n
  let B := ENNReal.ofReal (farHeight i j/r)
  have eqn : mollify (smoothingKernel n) (shellPiece i u) z =
      ∫ w, smoothingKernel n (z-w) • u w ∂shellMeasure i := by
    change (∫ w, smoothingKernel n (z-w) • (cylinder i).indicator u w) =
      ∫ w in cylinder i, smoothingKernel n (z-w) • u w
    rw [← integral_indicator (measurable_cylinder i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by by_cases hw : w ∈ cylinder i <;> simp [hw]
  rw [eqn]
  apply (enorm_integral_le_lintegral_enorm _).trans
  calc
    _ ≤ ∫⁻ w, (timeWindow z.1 r).indicator (fun y => B*‖u y‖ₑ) w ∂shellMeasure i := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurable_cylinder i)] with w hw
      by_cases e : smoothingKernel n (z-w) = 0
      · simp [e]
      · have ht : w ∈ timeWindow z.1 r := by
          change dist w.1 z.1 ≤ r
          rw [dist_comm,dist_eq_norm_sub]
          exact (norm_fst_le (z-w)).trans (smoothingKernel_displacement e)
        rw [indicator_of_mem ht,enorm_smul,Real.enorm_of_nonneg ((smoothingKernel_properties n).2.2.1 _)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (far_kernel_height n hs hz hw)) _
    _ = _ := by rw [lintegral_indicator (measurable_timeWindow _ _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem mollify_far_shell (n : ℕ) {i j : ℤ} (hs : i+2 ≤ j ∨ j+2 ≤ i)
    {u : SpaceTime → E} (hu : StronglyMeasurable u) :
    shellL2 volume (mollify (smoothingKernel n) (shellPiece i u)) j ≤
      ENNReal.ofReal (smoothingFarConstant*(Real.sqrt (sizeRatio i j))^3)*shellL2 volume u i := by
  let r := smoothingRadius n
  let B := ENNReal.ofReal (farHeight i j/r)
  let m (k : ℤ) := ENNReal.ofReal (2*r)*volume (shell k)
  let f (w : SpaceTime) := ‖u w‖ₑ^2
  let A := ENNReal.ofReal (smoothingFarConstant*(Real.sqrt (sizeRatio i j))^3)
  have fmeas : Measurable f := hu.enorm.pow_const (2:ℕ)
  have mb (k : ℤ) : m k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((shell_volume_bound k).trans_lt ENNReal.ofReal_lt_top).ne
  have pt {z : SpaceTime} (hz : z ∈ cylinder j) :
      ‖mollify (smoothingKernel n) (shellPiece i u) z‖ₑ^2 ≤
        (B^2*m i)*(∫⁻ w in timeWindow z.1 r, f w ∂shellMeasure i) := by
    have a := pow_le_pow_left' (mollify_piece_window n hs u hz) 2
    rw [mul_pow] at a
    have b := lintegral_square_le_mass ((shellMeasure i).restrict (timeWindow z.1 r)) hu.enorm.aemeasurable
    rw [Measure.restrict_apply_univ,window_measure] at b
    exact a.trans ((mul_le_mul_right b (B^2)).trans_eq (mul_assoc ..).symm)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two,mul_pow]
  change (eLpNorm _ 2 (shellMeasure j))^2 ≤ A^2 * (eLpNorm u 2 (shellMeasure i))^2
  rw [l2_square_integral,l2_square_integral]
  calc
    _ ≤ ∫⁻ z, (B^2*m i)*(∫⁻ w in timeWindow z.1 r, f w ∂shellMeasure i) ∂shellMeasure j := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurable_cylinder j)).mono (fun _ hz => pt hz)
    _ = ((B^2*m i)*m j) * (∫⁻ w, f w ∂shellMeasure i) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by dsimp [B]; finiteness) (mb i)),
        window_lintegral i j r fmeas]
      dsimp only [m]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (window_volume_cost (smoothingRadius_pos n) i j) _

def smoothingColumnConstant := max 8 smoothingFarConstant
theorem smoothingColumnConstant_pos : 0 < smoothingColumnConstant :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) (le_max_left ..)

theorem mollify_piece_shellL2 (n : ℕ) (i j : ℤ) {u : SpaceTime → E}
    (hu : AEStronglyMeasurable u volume) (h : sourceNorm volume u ≠ ⊤) :
    shellL2 volume (mollify (smoothingKernel n) (shellPiece i u)) j ≤
      ENNReal.ofReal (smoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3)*shellL2 volume u i := by
  by_cases hs : i+2 ≤ j ∨ j+2 ≤ i
  · have he := hu.ae_eq_mk
    have ep : shellPiece i u =ᵐ[volume] shellPiece i (hu.mk u) := he.indicator
    rw [mollify_congr_ae _ ep]
    have hi : shellL2 volume u i = shellL2 volume (hu.mk u) i := eLpNorm_congr_ae (ae_restrict_of_ae he)
    rw [hi]
    apply (mollify_far_shell n hs hu.stronglyMeasurable_mk).trans
    gcongr
    exact le_max_right ..
  · have hc : 1 ≤ smoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3 :=
      (near_ratio hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    calc
      _ ≤ eLpNorm (mollify (smoothingKernel n) (shellPiece i u)) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (shellPiece i u) 2 volume := mollify_l2_le (smoothingBump n) (shellPiece_memLp hu h i)
      _ = 1 * shellL2 volume u i := by rw [one_mul,shellPiece_l2]
      _ ≤ _ := mul_le_mul_left (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc) _

theorem mollify_piece_sourceNorm (n : ℕ) (i : ℤ) {u : SpaceTime → E}
    (hu : AEStronglyMeasurable u volume) (h : sourceNorm volume u ≠ ⊤) :
    sourceNorm volume (mollify (smoothingKernel n) (shellPiece i u)) ≤
      ENNReal.ofReal smoothingColumnConstant*(7/3 : ℝ≥0∞)*(weight i*shellL2 volume u i) :=
  sum_projection_column i smoothingColumnConstant_pos.le _ _ (fun j => mollify_piece_shellL2 n i j hu h)

end ChaplyginBlowup.Dyadic
