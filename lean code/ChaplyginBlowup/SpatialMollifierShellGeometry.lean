import ChaplyginBlowup.SpatialTranslationAverage
import ChaplyginBlowup.DyadicSmoothingGeometry

/-! Shell geometry of the actual pure spatial kernel. The separated-shell
bound retains three spatial dimensions and is uniform in the smoothing radius. -/

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

open Acoustic

private def spatialUnitVolume := (volume : Measure Space).real (closedBall 0 1)

private theorem spatialUnitVolume_pos : 0 < spatialUnitVolume :=
  ENNReal.toReal_pos (measure_closedBall_pos (volume : Measure Space) 0 zero_lt_one).ne'
    measure_closedBall_lt_top.ne

/-- The uniform constant in the height bound for the pure spatial kernel. -/
def spatialKernelHeight := 8 / spatialUnitVolume

theorem spatialKernelHeight_pos : 0 < spatialKernelHeight :=
  div_pos (by norm_num) spatialUnitVolume_pos

theorem spatialSmoothingKernel_height (n : ℕ) (x : Space) :
    spatialSmoothingKernel n x ≤ spatialKernelHeight / (smoothingRadius n)^3 := by
  have h := (spatialSmoothingBump n).normed_le_div_measure_closedBall_rIn (volume : Measure Space) x
  change spatialSmoothingKernel n x ≤
    1 / (volume : Measure Space).real (closedBall 0 (smoothingRadius n/2)) at h
  rw [Measure.addHaar_real_closedBall' volume 0 (half_pos (smoothingRadius_pos n)).le] at h
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at h
  apply h.trans_eq
  change 1 / ((smoothingRadius n/2)^3*spatialUnitVolume) =
    (8/spatialUnitVolume) / (smoothingRadius n)^3
  field_simp [spatialUnitVolume_pos.ne', (smoothingRadius_pos n).ne']
  ring

theorem spatialSmoothingKernel_le_of_separated_shells (n : ℕ) {i j : ℤ}
    (h : i+2 ≤ j ∨ j+2 ≤ i) {x y : Space} (hx : x ∈ shell j) (hy : y ∈ shell i) :
    spatialSmoothingKernel n (x-y) ≤
      8*spatialKernelHeight / (max (radius i) (radius j))^3 := by
  let M := max (radius i) (radius j)
  let r := smoothingRadius n
  have hM : 0 < M := (radius_pos i).trans_le (le_max_left ..)
  have hr : 0 < r := smoothingRadius_pos n
  by_cases hz : spatialSmoothingKernel n (x-y) = 0
  · rw [hz]
    exact (div_pos (mul_pos (by norm_num) spatialKernelHeight_pos) (pow_pos hM _)).le
  have hd := spatialSmoothingKernel_support n hz
  rw [mem_ball,dist_zero_right] at hd
  have hsep : M/2 ≤ r := (shell_gap h hx hy).trans hd.le
  calc
    _ ≤ spatialKernelHeight/r^3 := spatialSmoothingKernel_height n _
    _ = 8*spatialKernelHeight/(2*r)^3 := by field_simp [hr.ne']; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) spatialKernelHeight_pos.le)
        (pow_pos hM 3)
      exact pow_le_pow_left₀ hM.le (by linarith) 3

def spatialSmoothingFarConstant := 8*spatialKernelHeight*shellVolumeFactor

theorem spatialSmoothingFarConstant_pos : 0 < spatialSmoothingFarConstant :=
  mul_pos (mul_pos (by norm_num) spatialKernelHeight_pos) shellVolumeFactor_pos

theorem spatial_smoothing_shell_volume_cost (i j : ℤ) :
    (ENNReal.ofReal (8*spatialKernelHeight / (max (radius i) (radius j))^3))^2 *
      volume (shell i) * volume (shell j) ≤
    (ENNReal.ofReal (spatialSmoothingFarConstant*(Real.sqrt (sizeRatio i j))^3))^2 := by
  let a := radius i
  let b := radius j
  have ha : 0 < a := radius_pos i
  have hb : 0 < b := radius_pos j
  have hM : 0 < max a b := ha.trans_le (le_max_left ..)
  have hK : 0 ≤ 8*spatialKernelHeight / (max a b)^3 := by
    exact div_nonneg (mul_nonneg (by norm_num) spatialKernelHeight_pos.le) (pow_nonneg hM.le _)
  have hv₁ : 0 ≤ shellVolumeFactor*a^3 := mul_nonneg shellVolumeFactor_pos.le (pow_nonneg ha.le _)
  have hv₂ : 0 ≤ shellVolumeFactor*b^3 := mul_nonneg shellVolumeFactor_pos.le (pow_nonneg hb.le _)
  have hc : 0 ≤ spatialSmoothingFarConstant*(Real.sqrt (sizeRatio i j))^3 :=
    mul_nonneg spatialSmoothingFarConstant_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
  have hRatio : 0 ≤ sizeRatio i j := div_nonneg (le_min ha.le hb.le) hM.le
  calc
    _ ≤ (ENNReal.ofReal (8*spatialKernelHeight / (max a b)^3))^2 *
        ENNReal.ofReal (shellVolumeFactor*a^3) * ENNReal.ofReal (shellVolumeFactor*b^3) := by
      gcongr <;> apply shell_volume_bound
    _ = _ := by
      rw [← ENNReal.ofReal_pow hK,← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hv₁),← ENNReal.ofReal_pow hc]
      congr 1
      rw [mul_pow,show ∀ x : ℝ, (x^3)^2 = (x^2)^3 by intro x; ring,Real.sq_sqrt hRatio]
      change (8*spatialKernelHeight/(max a b)^3)^2*(shellVolumeFactor*a^3)*(shellVolumeFactor*b^3) =
        (8*spatialKernelHeight*shellVolumeFactor)^2*(min a b/max a b)^3
      rcases le_total a b with h|h
      · rw [max_eq_right h,min_eq_left h]; field_simp [hb.ne']
      · rw [max_eq_left h,min_eq_right h]; field_simp [ha.ne']

end ChaplyginBlowup.Dyadic
