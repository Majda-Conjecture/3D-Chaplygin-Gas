import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polynomial error retained in the normalized Newton readout pays
the differentiated enthalpy error at the selected packet frequency. -/

noncomputable section
namespace ChaplyginBlowup.Seed

theorem packet_newton_hessian_accuracy_of_retained_order
    {freq Y Dq : ℝ} {N q : ℕ} (hY : 2 ≤ Y) (scale : Y^4 = freq)
    (order : Dq+(q:ℝ)+20 ≤ N) :
    let err := freq^(-(N:ℝ)+Dq)
    0 ≤ err ∧ err ≤ 1 ∧ 6*err ≤ Y/freq^2 := by
  intro err
  have hY₁ := one_le_two.trans hY
  have hf₂ : 2 ≤ freq := (by norm_num : (2:ℝ) ≤ 2^4).trans
    ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hY 4).trans_eq scale)
  have hf := one_le_two.trans hf₂
  have hf₀ := zero_lt_one.trans_le hf
  have exponent : -(N:ℝ)+Dq ≤ -4 := by linarith only [order,(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have fourth : err ≤ (freq^4)⁻¹ := (Real.rpow_le_rpow_of_exponent_le hf exponent).trans_eq
    (by rw [Real.rpow_neg hf₀.le,Real.rpow_ofNat])
  have six : 6 ≤ Y*freq^2 := (by norm_num : (6:ℝ) ≤ 2*2^2).trans
    (mul_le_mul hY (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hf₂ 2) (by norm_num) (zero_le_one.trans hY₁))
  refine ⟨Real.rpow_nonneg hf₀.le _,Real.rpow_le_one_of_one_le_of_nonpos hf (by linarith only [exponent]),?_⟩
  calc
    6*err ≤ 6*(freq^4)⁻¹ := mul_le_mul_of_nonneg_left fourth (by norm_num)
    _ ≤ (Y*freq^2)*(freq^4)⁻¹ := mul_le_mul_of_nonneg_right six (by positivity)
    _ = _ := by field_simp [hf₀.ne']

end ChaplyginBlowup.Seed
