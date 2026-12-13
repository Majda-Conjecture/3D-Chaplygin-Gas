import ChaplyginBlowup.DerivativeWeight

noncomputable section

namespace ChaplyginBlowup.DerivativeWeight

theorem weight_mono_order {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) : Monotone fun k => weight k a r := by
  intro l k hlk
  unfold weight
  have hFactorial : (l.factorial:ℝ) ≤ (k.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le hlk
  have hCast : (l:ℝ) ≤ (k:ℝ) := by exact_mod_cast hlk
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ hr hlk) (pow_le_pow_left₀ (by positivity) hFactorial 2)
      (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCast 16) ha))
    (Real.exp_nonneg _) (by positivity)

end ChaplyginBlowup.DerivativeWeight
