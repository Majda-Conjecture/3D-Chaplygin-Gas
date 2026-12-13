import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Bound the partition count, change-of-variables costs, time length,
and velocity integral in the actual complete-flow estimate. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8500000 in
theorem completeFlow_weightedDisplacementCost_le_orderEnvelope
    {C G P V T Cmat Lv : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (hP : 1 ≤ P)
    (hV₀ : 0 ≤ V) (hT : 0 ≤ T) (hMat : 1 ≤ Cmat)
    (hLv : 0 ≤ Lv) (hLv₁ : Lv ≤ 1) (d r : ℕ) (hTime : 1+T ≤ P^d)
    (hPlog : Real.log P ≤ C*G) (hMlog : Real.log Cmat ≤ C*G)
    (hV : V ≤ Real.exp (C*G*((r:ℝ)+1)^16)) :
    let B := (3:ℝ)^r*((2:ℝ)^(r+4*(r+1)^3)*((2:ℝ)^r*(Lv*V)))
    (P^((6*d+3)*(r+1)+2*d)*Real.exp ((9+Real.log Cmat)*((r:ℝ)+1)^4))*(T*((r:ℝ)*B)) ≤
      Real.exp ((9*(d:ℝ)+23)*C*G*((r:ℝ)+1)^16) := by
  intro B
  let x := (r:ℝ)+1
  let g := C*G
  let u := x^16
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hx : 1 ≤ x := le_add_of_nonneg_left hr
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hgu : 0 ≤ g*u := by dsimp only [u]; positivity
  have hPower (j : ℕ) (hj : j ≤ 16) : x^j ≤ u := pow_le_pow_right₀ hx hj
  have hOne : 1 ≤ u := one_le_pow₀ hx
  have hrU : (r:ℝ) ≤ u := (le_add_of_nonneg_right zero_le_one).trans (by simpa only [pow_one] using hPower 1 (by decide))
  have hRV : (r:ℝ) ≤ g*u := hrU.trans (le_mul_of_one_le_left (by dsimp only [u]; positivity) hg)
  have hCut : ((6*(d:ℝ)+3)*x+3*(d:ℝ)) ≤ (9*(d:ℝ)+3)*u := by
    have hX : x ≤ u := by simpa only [pow_one] using hPower 1 (by decide)
    calc
      _ ≤ (6*(d:ℝ)+3)*u+3*(d:ℝ)*u := add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
        (le_mul_of_one_le_right (by positivity) hOne)
      _ = _ := by ring
  have hPpow : P^(((6*d+3)*(r+1)+2*d)+d) ≤ Real.exp ((9*(d:ℝ)+3)*g*u) := by
    let n := ((6*d+3)*(r+1)+2*d)+d
    have hn : (n:ℝ) = (6*(d:ℝ)+3)*x+3*(d:ℝ) := by dsimp only [n,x]; push_cast; ring
    have hn' : (n:ℝ) ≤ (9*(d:ℝ)+3)*u := hn.le.trans hCut
    change P^n ≤ _
    rw [← Real.exp_log (zero_lt_one.trans_le hP),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul hn' hPlog (Real.log_nonneg hP)
      (by positivity : 0 ≤ (9*(d:ℝ)+3)*u)).trans_eq (by ring))
  have hMcoef : 9+Real.log Cmat ≤ 10*g := by linarith only [hMlog,hg]
  have hMexp : Real.exp ((9+Real.log Cmat)*x^4) ≤ Real.exp (10*g*u) :=
    Real.exp_le_exp.mpr (mul_le_mul hMcoef (hPower 4 (by decide)) (by positivity [Real.log_nonneg hMat])
      (mul_nonneg (by norm_num) (zero_le_one.trans hg)))
  have hRexp : (r:ℝ) ≤ Real.exp (g*u) := by linarith only [hRV,Real.add_one_le_exp (g*u)]
  have hThree : (3:ℝ)^r ≤ Real.exp (2*g*u) := by
    have hLog : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _ = Real.exp ((r:ℝ)*Real.log 3) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3)]
      _ ≤ Real.exp (2*g*u) := Real.exp_le_exp.mpr
        ((mul_le_mul hRV hLog (Real.log_nonneg (by norm_num)) hgu).trans_eq (by ring))
  have hTwo : (2:ℝ)^(r+4*(r+1)^3+r) ≤ Real.exp (6*g*u) := by
    let n := r+4*(r+1)^3+r
    have hn : (n:ℝ) = 2*(r:ℝ)+4*x^3 := by dsimp only [n,x]; push_cast; ring
    have hNu : (n:ℝ) ≤ 6*u := by
      rw [hn]
      exact (add_le_add (mul_le_mul_of_nonneg_left hrU (by norm_num))
        (mul_le_mul_of_nonneg_left (hPower 3 (by decide)) (by norm_num))).trans_eq (by ring)
    have hN : (n:ℝ) ≤ 6*g*u := hNu.trans ((mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by dsimp only [u]; positivity) hg) (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))
    have hLog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change (2:ℝ)^n ≤ _
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    simpa only [mul_one] using Real.exp_le_exp.mpr (mul_le_mul hN hLog (Real.log_nonneg (by norm_num)) (by positivity))
  have hB : B ≤ Real.exp (2*g*u)*Real.exp (6*g*u)*Real.exp (g*u) := by
    dsimp only [B]
    have hD : Lv*V ≤ Real.exp (g*u) := (mul_le_of_le_one_left hV₀ hLv₁).trans hV
    calc
      _ = (3:ℝ)^r*(2:ℝ)^(r+4*(r+1)^3+r)*(Lv*V) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hThree hTwo (by positivity) (Real.exp_nonneg _)) hD
        (mul_nonneg hLv hV₀) (by positivity)
  have hCapT : T ≤ P^d := (le_add_of_nonneg_left zero_le_one).trans hTime
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  calc
    _ ≤ (P^((6*d+3)*(r+1)+2*d)*Real.exp ((9+Real.log Cmat)*x^4))*(P^d*((r:ℝ)*B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCapT (mul_nonneg hr hB₀)) (by positivity)
    _ = (P^(((6*d+3)*(r+1)+2*d)+d)*Real.exp ((9+Real.log Cmat)*x^4))*((r:ℝ)*B) := by rw [pow_add]; ring
    _ ≤ (Real.exp ((9*(d:ℝ)+3)*g*u)*Real.exp (10*g*u))*
        (Real.exp (g*u)*(Real.exp (2*g*u)*Real.exp (6*g*u)*Real.exp (g*u))) :=
      mul_le_mul (mul_le_mul hPpow hMexp (Real.exp_nonneg _) (Real.exp_nonneg _))
        (mul_le_mul hRexp hB hB₀ (Real.exp_nonneg _)) (mul_nonneg hr hB₀) (by positivity)
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      dsimp only [g,u,x]
      ring

end ChaplyginBlowup.Acoustic
