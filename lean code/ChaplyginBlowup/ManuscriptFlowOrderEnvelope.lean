import ChaplyginBlowup.DerivativeWeight

/-! The complete particle flow's order loss can be placed in the same
derivative class with a cost linear in the logarithmic gauge. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem manuscriptFlow_orderEnvelope_le_weight {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (n : ℕ) :
    Real.exp (C*G*((n:ℝ)+1)^16) ≤ Real.exp (C*G)*weight n ((2:ℝ)^16*(C*G)) 1 := by
  by_cases hn : n = 0
  · subst n
    simp [weight]
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : ((n:ℝ)+1)^16 ≤ (2:ℝ)^16*(n:ℝ)^16 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ 2*(n:ℝ) by linarith only [hn₁]) 16
    simpa only [mul_pow] using h
  have hExp : Real.exp (C*G*((n:ℝ)+1)^16) ≤ Real.exp (((2:ℝ)^16*(C*G))*(n:ℝ)^16) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hN (mul_nonneg hC (zero_le_one.trans hG))).trans_eq (by ring)
  have hFact : (1:ℝ) ≤ (n.factorial:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (Nat.factorial_pos n))
  have hScale : 1 ≤ Real.exp (C*G)*(n.factorial:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hC (zero_le_one.trans hG))) hFact
  refine hExp.trans ?_
  simp only [weight,one_pow,one_mul,← mul_assoc]
  exact le_mul_of_one_le_left (Real.exp_nonneg _) hScale

end ChaplyginBlowup.Acoustic
