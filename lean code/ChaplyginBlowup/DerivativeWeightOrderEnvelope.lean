import ChaplyginBlowup.DerivativeWeight

/-! Express the original factorial weight as an exponential of the
same order, retaining the separate costs of its three parameters. -/

noncomputable section

namespace ChaplyginBlowup.DerivativeWeight

set_option maxHeartbeats 6500000 in
theorem scaledWeight_le_orderEnvelope {H K A : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hA : 0 ≤ A) (n : ℕ) :
    H*weight n A K ≤ Real.exp ((Real.log H+Real.log K+A+2)*((n:ℝ)+1)^16) := by
  let x := (n:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ := zero_le_one.trans hx
  have hn : (n:ℝ) ≤ x := le_add_of_nonneg_right zero_le_one
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hPower (j : ℕ) (hj : j ≤ 16) : x^j ≤ x^16 := pow_le_pow_right₀ hx hj
  have h₁ : 1 ≤ x^16 := one_le_pow₀ hx
  have hn₁ : (n:ℝ) ≤ x^16 := hn.trans (by simpa only [pow_one] using hPower 1 (by decide))
  have hn₁₆ : (n:ℝ)^16 ≤ x^16 := pow_le_pow_left₀ hn₀ hn 16
  have hFact : (n.factorial:ℝ) ≤ x^n := by
    change (n.factorial:ℝ) ≤ ((n:ℝ)+1)^n
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have hFactPos : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlogX : Real.log x ≤ (n:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
    simpa only [x,add_sub_cancel_right] using h
  have hLogFact : Real.log (n.factorial:ℝ) ≤ x^16 := by
    calc
      _ ≤ Real.log (x^n) := Real.log_le_log hFactPos hFact
      _ = (n:ℝ)*Real.log x := Real.log_pow x n
      _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul_of_nonneg_left hlogX hn₀
      _ ≤ x^2 := (mul_le_mul hn hn hn₀ hx₀).trans_eq (pow_two x).symm
      _ ≤ _ := hPower 2 (by decide)
  have hH' := zero_lt_one.trans_le hH
  have hK' := zero_lt_one.trans_le hK
  have hSum : Real.log H+(n:ℝ)*Real.log K+2*Real.log (n.factorial:ℝ)+A*(n:ℝ)^16 ≤
      (Real.log H+Real.log K+A+2)*x^16 := by
    calc
      _ ≤ Real.log H*x^16+x^16*Real.log K+2*x^16+A*x^16 := by
        exact add_le_add (add_le_add (add_le_add
          (le_mul_of_one_le_right (Real.log_nonneg hH) h₁)
          (mul_le_mul_of_nonneg_right hn₁ (Real.log_nonneg hK)))
          (mul_le_mul_of_nonneg_left hLogFact (by norm_num))) (mul_le_mul_of_nonneg_left hn₁₆ hA)
      _ = _ := by ring
  calc
    H*weight n A K = Real.exp (Real.log H+(n:ℝ)*Real.log K+2*Real.log (n.factorial:ℝ)+A*(n:ℝ)^16) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hH',Real.exp_log hK',two_mul,
        Real.exp_add,Real.exp_log hFactPos]
      unfold weight
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hSum

end ChaplyginBlowup.DerivativeWeight
