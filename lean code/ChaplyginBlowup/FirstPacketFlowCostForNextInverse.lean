import ChaplyginBlowup.OuterUniformTailBudget

/-! The logarithmic distortion of the first corrected flow is paid by
the existing finite-order gate for the second packet. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

theorem first_packet_logflow_cost_for_next_inverse {z B : ℝ} (hz : 1 ≤ z)
    (hB : B ≤ (outerFastScale z 1)^(1/8:ℝ)) :
    B*(1+Real.log (outerLayerFrequency z 0)) ≤ 2*(outerFastScale z 2)^(7/16:ℝ) ∧
    B*(1+Real.log (outerLayerFrequency z 0)) ≤ 2*(1+z^2) := by
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hzPos : 0 < z := zero_lt_one.trans_le hz
  have scale1 : (outerFastScale z 1)^(1/8:ℝ) = z^(1/4:ℝ) := by
    change (z^2)^(1/8:ℝ) = _
    rw [← Real.rpow_natCast,← Real.rpow_mul hz₀]
    norm_num
  have scale2 : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
    rw [show outerFastScale z 2 = z^4 by change (z^2)^2 = _; ring]
    rw [← Real.rpow_natCast,← Real.rpow_mul hz₀]
    norm_num
  have hLog : Real.log (outerLayerFrequency z 0) = z^(3/2:ℝ) :=
    Real.log_exp _
  have base : B ≤ z^(1/4:ℝ) := hB.trans_eq scale1
  have first : B ≤ z^(7/4:ℝ) :=
    base.trans (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))
  have second : B*z^(3/2:ℝ) ≤ z^(7/4:ℝ) := calc
    _ ≤ z^(1/4:ℝ)*z^(3/2:ℝ) :=
      mul_le_mul_of_nonneg_right base (Real.rpow_nonneg hz₀ _)
    _ = _ := by rw [← Real.rpow_add hzPos]; norm_num
  have paid : B*(1+Real.log (outerLayerFrequency z 0)) ≤ 2*z^(7/4:ℝ) := by
    rw [hLog,mul_add,mul_one,two_mul]
    exact add_le_add first second
  refine ⟨paid.trans_eq (congrArg (2*·) scale2.symm),paid.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have wider : z^(7/4:ℝ) ≤ z^2 := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7:ℝ)/4 ≤ 2)
  exact wider.trans (le_add_of_nonneg_left zero_le_one)

end ChaplyginBlowup.Seed
