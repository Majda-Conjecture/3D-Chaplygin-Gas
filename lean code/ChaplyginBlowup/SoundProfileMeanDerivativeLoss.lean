import ChaplyginBlowup.DerivativeWeight

/-! The spatial inverse growth and the coordinate-array readout cost
fit in the manuscript's fixed-shift estimate at the total order. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem sqrtThree_array_factor_le (C : ℝ) (s m : ℕ) (hm : m ≤ s) :
    max 1 ((Real.sqrt 3)^m*C) ≤ (2:ℝ)^s*max 1 C := by
  have hS : Real.sqrt (3:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  · have hPow : (Real.sqrt 3)^m ≤ (2:ℝ)^s :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hS m).trans (pow_le_pow_right₀ (by norm_num) hm)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg (Real.sqrt_nonneg _) _)).trans
      (mul_le_mul_of_nonneg_right hPow (zero_le_one.trans (le_max_left _ _)))

set_option maxHeartbeats 8550000 in
theorem meanInverse_arrayGrowth_le_exp {P : ℝ} (hP : 2 ≤ P) (e d s l : ℕ) (hl : l ≤ s) :
    let grow := P^(e*(s+d+1)^2)*Real.exp ((e:ℝ)*((s:ℝ)+(d:ℝ)+1)^5)
    let B := 9+(e:ℝ)*(Real.log P*((d:ℝ)+1)^2+((d:ℝ)+1)^5)
    (3:ℝ)^l*(2:ℝ)^(l+4*(l+1)^3)*(2:ℝ)^(2*s)*grow ≤ Real.exp (B*((s:ℝ)+1)^15) := by
  intro grow B
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP₁
  have hL : (3:ℝ)^l ≤ (2:ℝ)^(2*s) := by
    calc
      _ ≤ (4:ℝ)^l := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (4:ℝ)^s := pow_le_pow_right₀ (by norm_num) hl
      _ = _ := by rw [pow_mul]; norm_num
  have hM : (2:ℝ)^(l+4*(l+1)^3) ≤ (2:ℝ)^(s+4*(s+1)^3) := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _))
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by convert Real.add_one_le_exp (1:ℝ) using 1 <;> norm_num
  let n : ℕ := 5*s+4*(s+1)^3
  have hs : (1:ℝ) ≤ (s:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hq (j : ℕ) (hj : j ≤ 15) : ((s:ℝ)+1)^j ≤ ((s:ℝ)+1)^15 := pow_le_pow_right₀ hs hj
  have hn : (n:ℝ) ≤ 9*((s:ℝ)+1)^15 := by
    have hq₁ := hq 1 (by decide)
    have hq₃ := hq 3 (by decide)
    dsimp only [n]
    push_cast
    simp only [pow_one] at hq₁
    linarith only [hq₁,hq₃]
  have h2n : (2:ℝ)^n ≤ Real.exp (9*((s:ℝ)+1)^15) := by
    calc
      _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) hTwo n
      _ = Real.exp (n:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hn
  have hDis : (s:ℝ)+(d:ℝ)+1 ≤ ((d:ℝ)+1)*((s:ℝ)+1) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hShift (j : ℕ) (hj : j ≤ 15) : ((s:ℝ)+(d:ℝ)+1)^j ≤ ((d:ℝ)+1)^j*((s:ℝ)+1)^15 := by
    refine (pow_le_pow_left₀ (by positivity) hDis j).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hq j hj) (by positivity)
  have hGrow : grow ≤ Real.exp ((e:ℝ)*(Real.log P*((d:ℝ)+1)^2+((d:ℝ)+1)^5)*((s:ℝ)+1)^15) := by
    have hPower (p : ℕ) : P^p = Real.exp ((p:ℝ)*Real.log P) := by
      rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hP₁)]
    dsimp only [grow]
    rw [hPower,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ ≤ (e:ℝ)*(((d:ℝ)+1)^2*((s:ℝ)+1)^15)*Real.log P+
          (e:ℝ)*(((d:ℝ)+1)^5*((s:ℝ)+1)^15) := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hShift 2 (by decide)) (by positivity)) hLog)
        (mul_le_mul_of_nonneg_left (hShift 5 (by decide)) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ((2:ℝ)^(2*s)*(2:ℝ)^(s+4*(s+1)^3))*(2:ℝ)^(2*s)*grow :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hL hM (by positivity) (by positivity))
        (by positivity)) (by dsimp only [grow]; positivity)
    _ = (2:ℝ)^n*grow := by
      rw [← pow_add,← pow_add,show 2*s+(s+4*(s+1)^3)+2*s = n by dsimp only [n]; omega]
    _ ≤ Real.exp (9*((s:ℝ)+1)^15)*
        Real.exp ((e:ℝ)*(Real.log P*((d:ℝ)+1)^2+((d:ℝ)+1)^5)*((s:ℝ)+1)^15) :=
      mul_le_mul h2n hGrow (by dsimp only [grow]; positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [B]; ring

end ChaplyginBlowup.Acoustic
