import ChaplyginBlowup.AcousticPhysicalFeedbackTame
import ChaplyginBlowup.WeightedInverseOrderBudget

/-! Arithmetic for the quartic coefficient in the weighted inverse
recurrence. Powers of the single-order factor absorb the numerical
constants without changing the placement of the high Sobolev norm. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- The factor at step `n → n+1`, before choosing the fixed exponent. -/
def inverseStepFactor (P : ℝ) (n : ℕ) : ℝ :=
  P^(n+2)*Real.exp (((n:ℝ)+2)^4)

theorem inverseStepFactor_pow (P : ℝ) (n d : ℕ) :
    inverseStepFactor P n ^ d = P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4) := by
  rw [inverseStepFactor, mul_pow, ← pow_mul, ← Real.exp_nat_mul, Nat.mul_comm (n+2) d]

theorem le_inverseStepFactor {P : ℝ} (hP : 2 ≤ P) (n : ℕ) : P ≤ inverseStepFactor P n := by
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  unfold inverseStepFactor
  exact ((pow_one P).symm.le.trans (pow_le_pow_right₀ hP₁ (by omega))).trans
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hP₁) _) (Real.one_le_exp (by positivity)))

theorem le_inverseStepFactor_pow_of_exponents {P x : ℝ} (hP : 1 ≤ P) {n d k : ℕ}
    (hk : k ≤ d*(n+2)) (hx : x ≤ (d:ℝ)*((n:ℝ)+2)^4) :
    P^k*Real.exp x ≤ inverseStepFactor P n ^ d := by
  rw [inverseStepFactor_pow]
  exact mul_le_mul (pow_le_pow_right₀ hP hk) (Real.exp_le_exp.mpr hx)
    (Real.exp_nonneg _) (pow_nonneg (zero_le_one.trans hP) _)

theorem pow_le_inverseStepFactor_pow {P : ℝ} (hP : 2 ≤ P) {n d k : ℕ}
    (hk : k ≤ d*(n+2)) : P^k ≤ inverseStepFactor P n ^ d := by
  simpa only [Real.exp_zero, mul_one] using
    le_inverseStepFactor_pow_of_exponents (one_le_two.trans hP) hk (by positivity : (0:ℝ) ≤ _)

theorem coordPow_le_inverseStepFactor_pow {P : ℝ} (hP : 2 ≤ P) {n k : ℕ}
    (hk : k ≤ n+2) : (3:ℝ)^k ≤ inverseStepFactor P n ^ 2 := by
  have h3 : (3:ℝ) ≤ P^2 := (by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans
    (pow_le_pow_left₀ zero_le_two hP _)
  calc
    _ ≤ (P^2)^k := pow_le_pow_left₀ (by norm_num) h3 _
    _ = P^(2*k) := (pow_mul P _ _).symm
    _ ≤ _ := pow_le_inverseStepFactor_pow hP (by omega)

theorem binaryPow_le_inverseStepFactor {P : ℝ} (hP : 2 ≤ P) {n k : ℕ}
    (hk : k ≤ n+2) : (2:ℝ)^k ≤ inverseStepFactor P n := by
  exact (pow_le_pow_left₀ zero_le_two hP _).trans (by
    simpa only [one_mul, pow_one] using
      pow_le_inverseStepFactor_pow (n := n) (d := 1) hP (by simpa only [one_mul] using hk))

theorem binarySquarePow_le_inverseStepFactor {P : ℝ} (hP : 2 ≤ P) {n k : ℕ}
    (hk : k ≤ n+2) : (2:ℝ)^(k^2) ≤ inverseStepFactor P n := by
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hn : (1:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk' : (k:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hk
  have hExp : ((k^2:ℕ):ℝ) ≤ ((n:ℝ)+2)^4 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2).trans (pow_le_pow_right₀ hn (by decide))
  calc
    _ ≤ (Real.exp 1)^(k^2) := pow_le_pow_left₀ zero_le_two h₂ _
    _ = Real.exp (↑(k^2:ℕ)) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by
      simpa only [pow_zero, one_mul, Nat.cast_one, pow_one] using
        le_inverseStepFactor_pow_of_exponents (d := 1) (k := 0) (n := n) (one_le_two.trans hP)
          (Nat.zero_le _) (by simpa only [Nat.cast_one, one_mul] using hExp)

private theorem orderCubic_le_orderQuartic {n k : ℕ} (hk : k ≤ n+2) :
    ((k:ℝ)+1)^3 ≤ 8*((n:ℝ)+2)^4 := by
  let N := (n:ℝ)+2
  have hN : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCast : (k:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hk
  calc
    _ ≤ (2*N)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hN,hCast]) _
    _ = 8*N^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide)) (by norm_num)

/-- The numerical part of the flux and scalar multiplication coefficient. -/
theorem acousticFluxCoefficient_le_inverseStepFactor_pow {P : ℝ} (hP : 2 ≤ P) {n k : ℕ}
    (hk : k ≤ n+2) :
    P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*(3:ℝ)^k ≤ inverseStepFactor P n ^ 64 := by
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have h3 : (3:ℝ) ≤ P^2 := (by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans
    (pow_le_pow_left₀ zero_le_two hP _)
  have h3k : (3:ℝ)^k ≤ P^(2*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h3 _
  calc
    _ ≤ P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*P^(2*k) :=
      mul_le_mul_of_nonneg_left h3k (by positivity : 0 ≤ P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3))
    _ = P^(4*(k+1)+2*k)*Real.exp (8*((k:ℝ)+1)^3) := by rw [pow_add]; ring
    _ ≤ _ := by
      apply le_inverseStepFactor_pow_of_exponents (one_le_two.trans hP) (by omega)
      calc
        _ ≤ 8*(8*((n:ℝ)+2)^4) :=
          mul_le_mul_of_nonneg_left (orderCubic_le_orderQuartic hk) (by norm_num)
        _ = _ := by norm_num [← mul_assoc]

/-- The positive-order feedback coefficient pays for the background norm
at the same order. The numerical exponent is uniform for every `k ≤ n+1`. -/
theorem acousticFeedbackCoefficient_abs_le_inverseStepFactor_pow
    {P R a C B : ℝ} (hP : 2 ≤ P) (hR : 1 ≤ R) (ha : |a| ≤ (3:ℝ)/2)
    {n k r : ℕ} (hk : k ≤ n+1) (hC : |C| ≤ P^r) (hB : 0 ≤ B) :
    |C*((max 1 R⁻¹)^(k+1)*acousticFeedbackDerivativeFactor a P k)*((3:ℝ)^(k+1)*B)| ≤
      inverseStepFactor P n ^ (r+97)*B := by
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hCoeff : 0 ≤ acousticFeedbackDerivativeFactor a P k := by
    unfold acousticFeedbackDerivativeFactor
    positivity
  have hK := physicalAcousticFeedback_highCoefficient_growth hP hR ha hC
    (show 0 ≤ (3:ℝ)^(k+1)*B by positivity) hB le_rfl
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (max 1 R⁻¹)^(k+1)*acousticFeedbackDerivativeFactor a P k by positivity),
    abs_of_nonneg (show 0 ≤ (3:ℝ)^(k+1)*B by positivity)]
  refine hK.trans (mul_le_mul_of_nonneg_right ?_ hB)
  apply le_inverseStepFactor_pow_of_exponents (one_le_two.trans hP)
  · have h := Nat.mul_le_mul_left (r+9) (show k+1 ≤ n+2 by omega)
    exact h.trans (Nat.mul_le_mul_right (n+2) (by omega))
  · have h := mul_le_mul_of_nonneg_left (orderCubic_le_orderQuartic (show k ≤ n+2 by omega))
      (by norm_num : (0:ℝ) ≤ 11)
    have h' : (88:ℝ) ≤ ((r+97:ℕ):ℝ) := by exact_mod_cast (show 88 ≤ r+97 by omega)
    calc
      _ ≤ 11*(8*((n:ℝ)+2)^4) := h
      _ = 88*((n:ℝ)+2)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity)

end ChaplyginBlowup.Acoustic
