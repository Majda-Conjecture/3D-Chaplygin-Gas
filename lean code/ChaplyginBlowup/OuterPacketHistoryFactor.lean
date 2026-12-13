import ChaplyginBlowup.OuterUniformTailBudget
import ChaplyginBlowup.ManuscriptFourierNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-! The scheduled frequency pays the finite Sobolev factor in the
completed-packet history estimate. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev

theorem outer_packet_history_factor_of_scheduled_order
    {z : ℝ} (j q : ℕ) (hq : 1 ≤ q)
    (order : ((q:ℝ)+1)^16 ≤ Real.sqrt (Real.sqrt (outerFastScale z j))) :
    let f := outerLayerFrequency z j
    let L := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    L*W/angularFourierFactor ≤ f := by
  intro f L W
  let x := outerFastScale z j
  let a : ℝ := (q:ℝ)+1
  have qa : (2:ℝ) ≤ a := by
    have h : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    dsimp only [a]
    linarith only [h]
  have lower : (2:ℝ)^16 ≤ a^16 := pow_le_pow_left₀ (by norm_num) qa _
  have hx : 1 ≤ x := Real.one_le_sqrt.mp (Real.one_le_sqrt.mp
    ((by norm_num : (1:ℝ) ≤ (2:ℝ)^16).trans (lower.trans order)))
  have cap : Real.sqrt (Real.sqrt x) ≤ x :=
    (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr hx))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hxpow : x ≤ x^(3/2:ℝ) := calc
    x = x^(1:ℝ) := (Real.rpow_one x).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have clock : a^16 ≤ x^(3/2:ℝ) := (order.trans cap).trans hxpow
  let m := (q+1)+q+(2*q+4*(q+1)^3)
  have ha : 1 ≤ a := one_le_two.trans qa
  have ha3 : a ≤ a^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ ha (by decide : 1 ≤ 3)
  have hNine : (9:ℝ) ≤ a^13 := (by norm_num : (9:ℝ) ≤ (2:ℝ)^13).trans
    (pow_le_pow_left₀ (by norm_num) qa 13)
  have hM : (m:ℝ) ≤ a^16 := calc
    _ ≤ 9*a^3 := by
      dsimp only [m,a] at ha3 ⊢
      push_cast
      have one : 1 ≤ (q:ℝ)+1 := ha
      nlinarith only [ha3,one]
    _ ≤ a^13*a^3 := mul_le_mul_of_nonneg_right hNine (pow_nonneg (zero_le_one.trans ha) _)
    _ = a^16 := by rw [← pow_add]
  have hLW : L*W = (2:ℝ)^m := by
    dsimp only [L,W,m]
    rw [← pow_add (2:ℝ) (q+1) q,← pow_add (2:ℝ) (2*q) (4*(q+1)^3),← pow_add]
  have hWeight : 1 ≤ Sobolev.angularFourierFactor := Real.one_le_sqrt.mpr <|
    one_le_pow₀ (((by norm_num : (1:ℝ) ≤ 2*3).trans
      (mul_le_mul_of_nonneg_left (le_of_lt Real.pi_gt_three) (by norm_num))))
  have hExpOne : (2:ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
  calc
    _ ≤ L*W := div_le_self (by dsimp only [L,W]; positivity) hWeight
    _ = (2:ℝ)^m := hLW
    _ ≤ (Real.exp 1)^m := pow_le_pow_left₀ (by norm_num) hExpOne m
    _ = Real.exp (m:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ f := by
      change Real.exp (m:ℝ) ≤ Real.exp (x^(3/2:ℝ))
      exact Real.exp_le_exp.mpr (hM.trans clock)

end ChaplyginBlowup.Seed
