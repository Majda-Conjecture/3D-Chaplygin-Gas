import ChaplyginBlowup.MollifierScale
import ChaplyginBlowup.ProjectionColumn

/-! Bounds on the height and support of the spacetime mollifier and the volume of three-dimensional annuli, uniform in the annular index and mollification radius. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace ChaplyginBlowup.Dyadic
open Acoustic

private def unitVolume := (volume : Measure SpaceTime).real (closedBall 0 1)
private theorem unitVolume_pos : 0 < unitVolume := ENNReal.toReal_pos
  (measure_closedBall_pos (volume : Measure SpaceTime) 0 zero_lt_one).ne' measure_closedBall_lt_top.ne

def kernelHeight := 16/unitVolume
theorem kernelHeight_pos : 0 < kernelHeight := div_pos (by norm_num) unitVolume_pos

theorem smoothingKernel_height (n : ℕ) (z : SpaceTime) : smoothingKernel n z ≤ kernelHeight/(smoothingRadius n)^4 := by
  have h := (smoothingBump n).normed_le_div_measure_closedBall_rIn (volume : Measure SpaceTime) z
  change smoothingKernel n z ≤ 1/(volume : Measure SpaceTime).real (closedBall 0 (smoothingRadius n/2)) at h
  rw [Measure.addHaar_real_closedBall' volume 0 (half_pos (smoothingRadius_pos n)).le] at h
  have dim : Module.finrank ℝ SpaceTime = 4 := by simp [SpaceTime,Space,Module.finrank_prod]
  rw [dim] at h
  apply h.trans_eq
  change 1/((smoothingRadius n/2)^4*unitVolume) = (16/unitVolume)/(smoothingRadius n)^4
  field_simp [unitVolume_pos.ne',(smoothingRadius_pos n).ne']
  <;> ring

theorem smoothingKernel_displacement {n : ℕ} {z w : SpaceTime} (h : smoothingKernel n (z-w) ≠ 0) :
    ‖z-w‖ ≤ smoothingRadius n := by
  have hs : z-w ∈ tsupport (smoothingKernel n) := subset_closure h
  rwa [(smoothingKernel_properties n).2.2.2.2,mem_closedBall,dist_zero_right] at hs

theorem shell_gap {i j : ℤ} (h : i+2 ≤ j ∨ j+2 ≤ i) {x y : Space} (hx : x ∈ shell j) (hy : y ∈ shell i) :
    max (radius i) (radius j)/2 ≤ ‖x-y‖ := by
  have mono : Monotone radius := fun _ _ e => zpow_le_zpow_right₀ (by norm_num) e
  rcases h with h|h
  · rw [max_eq_right (mono (by omega : i ≤ j))]
    exact shell_distance h hx hy
  · rw [max_eq_left (mono (by omega : j ≤ i)),norm_sub_rev]
    exact shell_distance h hy hx

def farHeight (i j : ℤ) := 8*kernelHeight / (max (radius i) (radius j))^3
theorem farHeight_pos (i j : ℤ) : 0 < farHeight i j :=
  div_pos (mul_pos (by norm_num) kernelHeight_pos) (pow_pos ((radius_pos i).trans_le (le_max_left ..)) _)

theorem far_kernel_height (n : ℕ) {i j : ℤ} (h : i+2 ≤ j ∨ j+2 ≤ i)
    {z w : SpaceTime} (hz : z.2 ∈ shell j) (hw : w.2 ∈ shell i) :
    smoothingKernel n (z-w) ≤ farHeight i j / smoothingRadius n := by
  let r := smoothingRadius n
  let M := max (radius i) (radius j)
  have hr : 0 < r := smoothingRadius_pos n
  have hM : 0 < M := (radius_pos i).trans_le (le_max_left ..)
  by_cases e : smoothingKernel n (z-w) = 0
  · rw [e]; exact (div_pos (farHeight_pos ..) hr).le
  have hsep : M/2 ≤ r := (shell_gap h hz hw).trans ((norm_snd_le (z-w)).trans (smoothingKernel_displacement e))
  calc
    _ ≤ kernelHeight/r^4 := smoothingKernel_height n _
    _ = 8*kernelHeight/(2*r)^3/r := by field_simp [hr.ne']; ring
    _ ≤ _ := by
      change _ ≤ 8*kernelHeight/M^3/r
      gcongr
      · exact (mul_nonneg (by norm_num) kernelHeight_pos.le)
      · linarith

def shellVolumeFactor : ℝ := 32*Real.pi/3
theorem shellVolumeFactor_pos : 0 < shellVolumeFactor := by unfold shellVolumeFactor; positivity
theorem shell_volume_bound (i : ℤ) : volume (shell i) ≤ ENNReal.ofReal (shellVolumeFactor*(radius i)^3) := by
  apply (shell_volume i).trans_eq
  rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) (radius_pos i).le),← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) (radius_pos i).le) 3)]
  congr 1
  unfold shellVolumeFactor
  ring

def smoothingFarConstant := 16*kernelHeight*shellVolumeFactor
theorem smoothingFarConstant_pos : 0 < smoothingFarConstant :=
  mul_pos (mul_pos (by norm_num) kernelHeight_pos) shellVolumeFactor_pos

theorem window_volume_cost {r : ℝ} (hr : 0 < r) (i j : ℤ) :
    (ENNReal.ofReal (farHeight i j/r))^2 * (ENNReal.ofReal (2*r)*volume (shell i)) *
      (ENNReal.ofReal (2*r)*volume (shell j)) ≤ (ENNReal.ofReal (smoothingFarConstant*(Real.sqrt (sizeRatio i j))^3))^2 := by
  let a := radius i
  let b := radius j
  have ha : 0 < a := radius_pos i
  have hb : 0 < b := radius_pos j
  have hv := shellVolumeFactor_pos
  have hk := kernelHeight_pos
  have hm : 0 ≤ sizeRatio i j := div_nonneg (le_min ha.le hb.le) (ha.le.trans (le_max_left ..))
  have root : ((Real.sqrt (sizeRatio i j))^3)^2 = (sizeRatio i j)^3 := by
    rw [show ∀ x : ℝ, (x^3)^2 = (x^2)^3 by intro x; ring,Real.sq_sqrt hm]
  calc
    _ ≤ (ENNReal.ofReal (farHeight i j/r))^2 * (ENNReal.ofReal (2*r)*ENNReal.ofReal (shellVolumeFactor*a^3)) *
        (ENNReal.ofReal (2*r)*ENNReal.ofReal (shellVolumeFactor*b^3)) := by gcongr <;> apply shell_volume_bound
    _ = _ := by
      have hp := (div_pos (farHeight_pos i j) hr).le
      have hd : 0 ≤ 2*r := by positivity
      have hv₁ : 0 ≤ shellVolumeFactor*a^3 := by positivity
      have hv₂ : 0 ≤ shellVolumeFactor*b^3 := by positivity
      have hC : 0 ≤ smoothingFarConstant*(Real.sqrt (sizeRatio i j))^3 := by
        exact mul_nonneg smoothingFarConstant_pos.le (by positivity)
      rw [← ENNReal.ofReal_pow hp,← ENNReal.ofReal_mul hd,← ENNReal.ofReal_mul hd,
        ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (mul_nonneg hd hv₁)),
        ← ENNReal.ofReal_pow hC]
      congr 1
      rw [mul_pow,root]
      change (8*kernelHeight/(max a b)^3/r)^2*(2*r*(shellVolumeFactor*a^3))*(2*r*(shellVolumeFactor*b^3)) =
        (16*kernelHeight*shellVolumeFactor)^2 * (min a b/max a b)^3
      rcases le_total a b with h|h
      · rw [max_eq_right h,min_eq_left h]; field_simp [hr.ne',hb.ne']; ring
      · rw [max_eq_left h,min_eq_right h]; field_simp [hr.ne',ha.ne']; ring

theorem near_ratio {i j : ℤ} (h : ¬(i+2 ≤ j ∨ j+2 ≤ i)) : 1 ≤ 8*(Real.sqrt (sizeRatio i j))^3 := by
  have mono : Monotone radius := fun _ _ e => zpow_le_zpow_right₀ (by norm_num) e
  have hij := mono (by omega : j ≤ i+1)
  have hji := mono (by omega : i ≤ j+1)
  rw [radius_succ] at hij hji
  have hratio : 1/2 ≤ sizeRatio i j := by
    unfold sizeRatio
    rcases le_total (radius i) (radius j) with e|e
    · rw [min_eq_left e,max_eq_right e,le_div_iff₀ (radius_pos j)]; linarith
    · rw [min_eq_right e,max_eq_left e,le_div_iff₀ (radius_pos i)]; linarith
  have hroot : 1/2 ≤ Real.sqrt (sizeRatio i j) := Real.le_sqrt_of_sq_le (by linarith)
  calc
    (1:ℝ) = 8*(1/2 : ℝ)^3 := by norm_num
    _ ≤ _ := by gcongr

end ChaplyginBlowup.Dyadic
