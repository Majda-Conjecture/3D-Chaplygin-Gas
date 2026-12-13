import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The conversion from coordinate Sobolev words to the weighted
Fréchet jets has logarithmic order at most sixteen. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem flow_traceCoordinateLoss_le_exp (m : ℕ) :
    (3:ℝ)^m*((2:ℝ)^(m+4*(m+1)^3)*(2:ℝ)^m) ≤ Real.exp (8*((m:ℝ)+1)^16) := by
  let x := (m:ℝ)+1
  let u := x^16
  let k := m+4*(m+1)^3+m
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hu : 0 ≤ u := pow_nonneg (zero_le_one.trans hx) _
  have hm : (m:ℝ) ≤ u := by
    have h := pow_le_pow_right₀ hx (show (1:ℕ)≤16 by decide)
    exact (le_add_of_nonneg_right zero_le_one).trans (by simpa only [pow_one] using h)
  have hk : (k:ℝ) ≤ 6*u := by
    have hEq : (k:ℝ) = 2*(m:ℝ)+4*x^3 := by dsimp only [k,x]; push_cast; ring
    rw [hEq]
    have h3 := pow_le_pow_right₀ hx (show (3:ℕ)≤16 by decide)
    exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))).trans_eq (by ring)
  have hLog₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hLog₃ : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h₂ : (2:ℝ)^k ≤ Real.exp (6*u) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    simpa only [mul_one] using Real.exp_le_exp.mpr (mul_le_mul hk hLog₂ (Real.log_nonneg (by norm_num)) (by positivity))
  have h₃ : (3:ℝ)^m ≤ Real.exp (2*u) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<3),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul hm hLog₃ (Real.log_nonneg (by norm_num)) hu).trans_eq (by ring))
  calc
    _ = (3:ℝ)^m*(2:ℝ)^k := by
      dsimp only [k]
      rw [pow_add (2:ℝ) (m+4*(m+1)^3) m]
    _ ≤ Real.exp (2*u)*Real.exp (6*u) := mul_le_mul h₃ h₂ (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [u,x]; ring

end ChaplyginBlowup.Acoustic
