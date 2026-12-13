import ChaplyginBlowup.ProfileForwardLabelCylinderWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pay the actual (L^2) change of variables in both directions of
the finite transverse profile estimate. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

/-- The Jacobian and displacement factor of the weighted cylinder
remains in the same logarithmic envelope on the common radius. -/
theorem profilePullbackWeightDistortion_le_exp {Δ J R w U : ℝ}
    (hU : 1 ≤ U) (hR : 1 ≤ R) (hΔ : 0 ≤ Δ) (hΔU : Δ ≤ Real.exp U)
    (hJ : 0 ≤ J) (hJU : J ≤ Real.exp U) (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2) :
    ((1+Δ/R)^(2*w)*J)^(1/(2:ℝ≥0∞)).toReal ≤ Real.exp (4*U) := by
  have hU₀ := zero_le_one.trans hU
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hb : 0 ≤ 1+Δ/R := add_nonneg zero_le_one (div_nonneg hΔ hR₀.le)
  have hbU : 1+Δ/R ≤ Real.exp (2*U) := by
    have h₂ : 2 ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
    calc
      _ ≤ Real.exp U+Real.exp U := add_le_add (Real.one_le_exp hU₀) ((div_le_self hΔ hR).trans hΔU)
      _ = Real.exp U*2 := by ring
      _ ≤ Real.exp U*Real.exp U := mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
      _ = _ := by rw [two_mul,Real.exp_add]
  have hW : (1+Δ/R)^(2*w) ≤ Real.exp (6*U) := by
    calc
      _ ≤ (Real.exp (2*U))^(2*w) := Real.rpow_le_rpow hb hbU (by positivity)
      _ = Real.exp ((2*U)*(2*w)) := by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hw' hU₀])
  have hProd : (1+Δ/R)^(2*w)*J ≤ Real.exp (7*U) := by
    calc
      _ ≤ Real.exp (6*U)*Real.exp U := mul_le_mul hW hJU hJ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [show (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) by norm_num [ENNReal.toReal_div],← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_left (Real.exp_nonneg _)).mpr ?_
  calc
    _ ≤ Real.exp (7*U) := hProd
    _ ≤ Real.exp (8*U) := Real.exp_le_exp.mpr (by linarith only [hU₀])
    _ = _ := by rw [pow_two,← Real.exp_add]; congr 1; ring

end ChaplyginBlowup.Acoustic
