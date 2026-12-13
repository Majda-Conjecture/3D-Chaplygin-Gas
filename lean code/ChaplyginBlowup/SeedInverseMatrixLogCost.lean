import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The fixed number of products in eq:flow-time-chain changes the
logarithmic derivative budget by a fixed factor. -/

noncomputable section

namespace ChaplyginBlowup.Seed

theorem inverse_matrix_log_cost {H K A : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hA : 0 ≤ A) :
    let M := 200*K^3*H^2
    let r := (K*H+2)*Real.exp A
    1 ≤ M ∧ 1 ≤ r ∧
      Real.log M+Real.log r+A ≤ 201+4*Real.log K+3*(Real.log H+A) := by
  intro M r
  have Kp := zero_lt_one.trans_le hK
  have Hp := zero_lt_one.trans_le hH
  have KH := one_le_mul_of_one_le_of_one_le hK hH
  have Ep := Real.exp_pos A
  have three : K*H+2 ≤ 3*(K*H) := by linarith only [KH]
  have costR : Real.log (K*H+2) ≤ Real.log 3+Real.log K+Real.log H := by
    have pos : 0 < K*H+2 := by positivity
    refine (Real.log_le_log pos three).trans_eq ?_
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (mul_pos Kp Hp).ne',
      Real.log_mul Kp.ne' Hp.ne']
    ring
  have M₁ : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)) (one_le_pow₀ hH)
  have r₁ : 1 ≤ r :=
    one_le_mul_of_one_le_of_one_le (KH.trans (le_add_of_nonneg_right (by norm_num))) (Real.one_le_exp hA)
  refine ⟨M₁,r₁,?_⟩
  dsimp only [M,r]
  rw [Real.log_mul (mul_pos (by norm_num) (pow_pos Kp 3)).ne' (pow_pos Hp 2).ne',
    Real.log_mul (by norm_num : (200:ℝ) ≠ 0) (pow_pos Kp 3).ne',
    Real.log_mul (by positivity : K*H+2 ≠ 0) Ep.ne',Real.log_exp,Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [costR,hA,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end ChaplyginBlowup.Seed
