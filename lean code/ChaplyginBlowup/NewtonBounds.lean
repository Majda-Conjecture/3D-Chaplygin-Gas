import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Quantitative bounds on the residual and the loss of derivatives in the Newton iteration. -/
noncomputable section

namespace ChaplyginBlowup.Newton

def ratio : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 30)

theorem ratio_pos : 0 < ratio := Real.rpow_pos_of_pos (by norm_num) _

theorem ratio_lt_one : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Each step uses δₙ twice, giving a total loss of one half. -/
def radiusLoss (n : ℕ) : ℝ := (1 - ratio) / 4 * ratio ^ n

theorem radiusLoss_pos (n : ℕ) : 0 < radiusLoss n := by
  unfold radiusLoss
  exact mul_pos (div_pos (sub_pos.mpr ratio_lt_one) (by norm_num)) (pow_pos ratio_pos _)

theorem radiusLoss_sum :
    Summable radiusLoss ∧ (∑' n : ℕ, radiusLoss n) = 1 / 4 := by
  refine ⟨(summable_geometric_of_lt_one ratio_pos.le ratio_lt_one).mul_left _, ?_⟩
  simp only [radiusLoss, tsum_mul_left, tsum_geometric_of_lt_one ratio_pos.le ratio_lt_one]
  field_simp [(sub_pos.mpr ratio_lt_one).ne']

theorem radiusLoss_cost :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (radiusLoss n)⁻¹ ^ (15 : ℕ) = A * Real.sqrt 2 ^ n := by
  let a := (1 - ratio) / 4
  have ha : 0 < a := div_pos (sub_pos.mpr ratio_lt_one) (by norm_num)
  have hq : ratio⁻¹ ^ (15 : ℕ) = Real.sqrt 2 := by
    rw [ratio, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
    congr 1
    norm_num
  refine ⟨a⁻¹ ^ (15 : ℕ), pow_pos (inv_pos.mpr ha) _, fun n => ?_⟩
  change (a * ratio ^ n)⁻¹ ^ (15 : ℕ) = _
  rw [mul_inv_rev, mul_pow, ← inv_pow ratio n, ← pow_mul, Nat.mul_comm n 15, pow_mul, hq, mul_comm]

/-- Squaring the residual produces the exponent 2ⁿ, which grows strictly faster than the loss exponent (√2)ⁿ. -/
theorem residual_bound {R : ℕ → ℝ} {A B : ℝ} (hR : ∀ n, 0 ≤ R n)
    (hinit : R 0 ≤ Real.exp (-A - B))
    (hstep : ∀ n, R (n + 1) ≤
      Real.exp ((2 - Real.sqrt 2) * B * Real.sqrt 2 ^ n) * R n ^ (2 : ℕ)) :
    ∀ n, R n ≤ Real.exp (-((2 : ℝ) ^ n * A) - Real.sqrt 2 ^ n * B) := by
  intro n
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hinit
  | succ n ih =>
    refine (hstep n).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR n) ih 2) (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, pow_succ, pow_succ]
    congr 1
    push_cast
    ring

private theorem succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [show 0 ≤ (n : ℝ) by positivity]

/-- The doubly exponential bounds on the corrections sum to at most twice the bound on the first correction. -/
theorem correction_budget {A : ℝ} (hA : 0 ≤ A) (hsmall : Real.exp (-A) ≤ 1 / 2) :
    Summable (fun n : ℕ => Real.exp (-((2 : ℝ) ^ n * A))) ∧
    (∑' n : ℕ, Real.exp (-((2 : ℝ) ^ n * A))) ≤ 2 * Real.exp (-A) := by
  let q := Real.exp (-A)
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := hsmall.trans_lt (by norm_num)
  have hg : Summable (fun n : ℕ => q ^ (n + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hq hq₁).mul_left q
  have hle (n : ℕ) : Real.exp (-((2 : ℝ) ^ n * A)) ≤ q ^ (n + 1) := by
    rw [show q = Real.exp (-A) from rfl, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (succ_le_two_pow n) hA]
  have hs := Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle hg
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [← one_div]
    have hhalf : q ≤ 1/2 := hsmall
    exact (div_le_iff₀ (sub_pos.mpr hq₁)).mpr (by linarith)
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans ?_⟩
  simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq hq₁]
  calc
    q * (1 - q)⁻¹ ≤ q * 2 := mul_le_mul_of_nonneg_left hinv hq
    _ = 2 * q := mul_comm ..

end ChaplyginBlowup.Newton
