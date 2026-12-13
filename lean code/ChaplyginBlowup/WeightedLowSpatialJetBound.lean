import ChaplyginBlowup.SeedWeightedSpatialJets

/-! A common logarithmic bound controls the unweighted low spatial
derivatives of each measured field at the same radius. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem WeightedSpatialJets.low_spatial_jet_le_exp_of_log_cost
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R A r H B : ℝ} {f : Space → E} (jets : WeightedSpatialJets (5/4) R A r H f)
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (cost : Real.log H+Real.log r+A ≤ B)
    (m : ℕ) (hm : m ≤ 3) (x : Space) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ 36*Real.exp ((3:ℝ)^16*B) := by
  have hLogH := Real.log_nonneg hH
  have hLogR := Real.log_nonneg hr
  have hmR : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hm₀ : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have hRate : Real.log H+(m:ℝ)*Real.log r+A*(m:ℝ)^16 ≤ (3:ℝ)^16*B := calc
    _ ≤ (3:ℝ)^16*(Real.log H+Real.log r+A) := by
      have hmPow := pow_le_pow_left₀ hm₀ hmR 16
      nlinarith only [mul_le_mul_of_nonneg_right hmPow hA,mul_le_mul_of_nonneg_right hmR hLogR,hLogH,hLogR]
    _ ≤ _ := mul_le_mul_of_nonneg_left cost (by positivity)
  have hWeight : 1 ≤ conjugatingWeight (5/4) R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have deriv := (le_mul_of_one_le_left (norm_nonneg _) hWeight).trans ((jets m).2.2 x)
  have budget : H*weight m A r =
      (m.factorial:ℝ)^2*Real.exp (Real.log H+(m:ℝ)*Real.log r+A*(m:ℝ)^16) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hH),Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le hr)]
    unfold weight
    ring
  have factorial : (m.factorial:ℝ) ≤ 6 := by
    exact_mod_cast (show m.factorial ≤ 6 from Nat.factorial_le hm)
  have count : (m.factorial:ℝ)^2 ≤ 36 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) factorial 2).trans_eq (by norm_num)
  rw [budget] at deriv
  exact deriv.trans (mul_le_mul count (Real.exp_le_exp.mpr hRate) (Real.exp_nonneg _) (by norm_num))

end ChaplyginBlowup.Seed
