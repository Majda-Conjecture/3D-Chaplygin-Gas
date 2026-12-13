import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! The fixed second-order weight of the real parent and inverse ray
uses their common logarithmic cost at the same closed window. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open DerivativeWeight

theorem first_packet_parent_order_two_cost {H r A L B Λ : ℝ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hL : 1 ≤ L) (hΛ : 1 ≤ Λ) :
    Real.log H+Real.log r+A+Real.log L ≤ B*Λ →
    H*weight 2 A r ≤ Real.exp ((1+(2:ℝ)^16*B+Real.log 4)*Λ) := by
  intro hCost
  let M : ℝ := (2:ℝ)^16
  have hM : 2 ≤ M := by norm_num [M]
  have hH₀ := zero_lt_one.trans_le hH
  have hr₀ := zero_lt_one.trans_le hr
  have hPow : Real.exp (2*Real.log r) = r^2 := by
    rw [show 2*Real.log r = ((2:ℕ):ℝ)*Real.log r from rfl,Real.exp_nat_mul,Real.exp_log hr₀]
  have hExpr : H*weight 2 A r = Real.exp (Real.log H+2*Real.log r+Real.log 4+M*A) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hH₀,hPow,Real.exp_log (by norm_num : (0:ℝ) < 4)]
    simp only [weight,show (2:ℕ).factorial = 2 by decide,Nat.cast_ofNat,M]
    rw [mul_comm A ((2:ℝ)^16)]
    ring
  have hFixed : Real.log H+2*Real.log r+M*A ≤ M*(Real.log H+Real.log r+A+Real.log L) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ((by norm_num : (1:ℝ) ≤ 2).trans hM)) (Real.log_nonneg hH),
      mul_nonneg (sub_nonneg.mpr hM) (Real.log_nonneg hr),
      mul_nonneg (zero_le_two.trans hM) (Real.log_nonneg hL)]
  rw [hExpr]
  apply Real.exp_le_exp.mpr
  change _ ≤ (1+M*B+Real.log 4)*Λ
  have hc := hFixed.trans (mul_le_mul_of_nonneg_left hCost (zero_le_two.trans hM))
  have hp := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hΛ
  nlinarith only [hc,hp,zero_le_one.trans hΛ]

end ChaplyginBlowup.Seed
