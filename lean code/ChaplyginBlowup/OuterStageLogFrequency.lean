import ChaplyginBlowup.OuterUniformTailBudget

/-! Read the cost of the selected derivative order against that layer's
actual log frequency in eq:round7-outer-uniform-payments. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

theorem outer_log_frequency_pays_scheduled_cost
    {z D E U L : ℝ} (n : ℕ) (hx : 1 ≤ outerFastScale z n)
    (hD : 0 ≤ D) (cost : U ≤ E*outerFastScale z n) (selected : D*E ≤ L)
    (schedule : L ≤ Real.sqrt (Real.sqrt (outerFastScale z n))) :
    D*U ≤ Real.log (outerLayerFrequency z n) := by
  let x := outerFastScale z n
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ D*(E*x) := mul_le_mul_of_nonneg_left cost hD
    _ = (D*E)*x := (mul_assoc _ _ _).symm
    _ ≤ L*x := mul_le_mul_of_nonneg_right selected hxpos.le
    _ ≤ Real.sqrt x*x := mul_le_mul_of_nonneg_right
      (schedule.trans (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr hx)))) hxpos.le
    _ = x^(1/2:ℝ)*x^(1:ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_one]
    _ = x^(3/2:ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    _ = _ := (Real.log_exp _).symm

end ChaplyginBlowup.Seed
