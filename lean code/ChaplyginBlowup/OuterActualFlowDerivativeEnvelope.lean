import ChaplyginBlowup.DerivativeWeight

/-! The numerical payment in eq:round7-outer-actual-class-update.
It applies to the common state and flow parameters of an actual stage. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open DerivativeWeight

theorem outer_stage_weight_of_logarithmic_class {y L C H r A : ℝ}
    (hy : 1 ≤ y) (hL : 16*(1+C) ≤ L) (hSchedule : L ≤ y^(1/8:ℝ))
    (hC : 0 ≤ C) (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A)
    (cost : Real.log H+Real.log r+A ≤ C*(1+y^(3/4:ℝ))) (m : ℕ) :
    H*weight m A r ≤ (m.factorial:ℝ)^2 * Real.exp (2*y^(7/8:ℝ)*(1+(m:ℝ)^16)) := by
  have yp := zero_lt_one.trans_le hy
  have Hp := zero_lt_one.trans_le hH
  have rp := zero_lt_one.trans_le hr
  have b := Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 3/4)
  have product : y^(1/8:ℝ)*y^(3/4:ℝ) = y^(7/8:ℝ) := by
    rw [← Real.rpow_add yp]
    norm_num
  have rate : C*(1+y^(3/4:ℝ)) ≤ 2*y^(7/8:ℝ) := calc
    _ ≤ C*(2*y^(3/4:ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [b]) hC
    _ ≤ y^(1/8:ℝ)*(2*y^(3/4:ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hL,hSchedule,hC])
      (by positivity)
    _ = _ := by rw [← product]; ring
  have mn : (m:ℝ) ≤ 1+(m:ℝ)^16 := by
    cases m with
    | zero => norm_num
    | succ m =>
      have hm : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
      exact ((by simpa only [pow_one] using pow_le_pow_right₀ hm (by decide : 1 ≤ 16)) :
        ((m+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^16).trans (le_add_of_nonneg_left zero_le_one)
  have aa : 0 ≤ (m:ℝ)^16 := by positivity
  have powerCost : Real.log H+(m:ℝ)*Real.log r+A*(m:ℝ)^16 ≤ 2*y^(7/8:ℝ)*(1+(m:ℝ)^16) := calc
    _ ≤ (1+(m:ℝ)^16)*(Real.log H+Real.log r+A) := by
      have hx := le_mul_of_one_le_left (Real.log_nonneg hH) (le_add_of_nonneg_right aa)
      have hz := mul_le_mul_of_nonneg_right mn (Real.log_nonneg hr)
      have hweight : (m:ℝ)^16 ≤ 1+(m:ℝ)^16 := le_add_of_nonneg_left zero_le_one
      have ha := mul_le_mul_of_nonneg_left hweight hA
      nlinarith only [hx,hz,ha]
    _ ≤ (1+(m:ℝ)^16)*(2*y^(7/8:ℝ)) :=
      mul_le_mul_of_nonneg_left (cost.trans rate) (by positivity)
    _ = _ := by ring
  have read : H*r^m*Real.exp (A*(m:ℝ)^16) = Real.exp (Real.log H+(m:ℝ)*Real.log r+A*(m:ℝ)^16) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_log Hp,Real.exp_nat_mul,Real.exp_log rp]
  have amp := Real.exp_le_exp.mpr powerCost
  rw [← read] at amp
  unfold weight
  calc
    _ = (m.factorial:ℝ)^2*(H*r^m*Real.exp (A*(m:ℝ)^16)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left amp (sq_nonneg _)

end ChaplyginBlowup.Seed
