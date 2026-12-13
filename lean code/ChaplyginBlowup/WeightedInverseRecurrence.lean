import ChaplyginBlowup.WeightedInverseOrderBudget

/-! Compose the order-j estimates in their causal order. In
particular the pressure used in the Bessel source is from order j-1. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10000000 in
theorem weightedInverse_recursion_of_staged_bounds {P F U B F₀ pressure source velocity acoustic : ℝ}
    (hP : 2 ≤ P) (j a : ℕ) (hD : 0 ≤ F+U+B*F₀) :
    let D := F+U+B*F₀
    let A := P^(a*(j+1))*Real.exp ((a:ℝ)*((j:ℝ)+1)^4)
    pressure ≤ A*D →
    source ≤ A*(D+pressure) →
    velocity ≤ A*(D+source) →
    acoustic ≤ A*(D+velocity+pressure) →
    velocity+acoustic ≤
      P^((4*a+3)*(j+1))*Real.exp (((4*a+3:ℕ):ℝ)*((j:ℝ)+1)^4)*D := by
  intro D A hp hs hv hAc
  let x := (j:ℝ)+1
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁)
    (Real.one_le_exp (by positivity))
  have hA₀ := zero_le_one.trans hA
  have hUD (k : ℕ) : D ≤ A^k*D :=
    le_mul_of_one_le_left hD (one_le_pow₀ hA)
  have hp₃ : pressure ≤ A^3*D := hp.trans (mul_le_mul_of_nonneg_right
    (by simpa only [pow_one] using pow_le_pow_right₀ hA (by norm_num : (1:ℕ) ≤ 3)) hD)
  have hS : source ≤ 2*A^2*D := by
    calc
      _ ≤ A*(D+pressure) := hs
      _ ≤ A*(A*D+A*D) := mul_le_mul_of_nonneg_left
        (add_le_add (by simpa only [pow_one] using hUD 1) hp) hA₀
      _ = _ := by ring
  have hV : velocity ≤ 3*A^3*D := by
    calc
      _ ≤ A*(D+source) := hv
      _ ≤ A*(A^2*D+2*A^2*D) := mul_le_mul_of_nonneg_left (add_le_add (hUD 2) hS) hA₀
      _ = _ := by ring
  have hW : acoustic ≤ 5*A^4*D := by
    calc
      _ ≤ A*(D+velocity+pressure) := hAc
      _ ≤ A*(A^3*D+3*A^3*D+A^3*D) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hUD 3) hV) hp₃) hA₀
      _ = _ := by ring
  have hV₄ : velocity ≤ 3*A^4*D :=
    hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hA (by norm_num : (3:ℕ) ≤ 4)) (by norm_num)) hD)
  have hEight : (8:ℝ) ≤ P^(3*(j+1)) := by
    calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ P^3 := pow_le_pow_left₀ zero_le_two hP _
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
  have hA4 : A^4 = P^(4*a*(j+1))*Real.exp ((4*(a:ℝ))*x^4) := by
    dsimp only [A,x]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  calc
    _ ≤ 3*A^4*D+5*A^4*D := add_le_add hV₄ hW
    _ = 8*A^4*D := by ring
    _ ≤ P^(3*(j+1))*A^4*D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEight (by positivity)) hD
    _ = P^((4*a+3)*(j+1))*Real.exp ((4*(a:ℝ))*x^4)*D := by
      rw [hA4,show (4*a+3)*(j+1) = 3*(j+1)+4*a*(j+1) by ring,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith [pow_nonneg (by positivity : 0 ≤ x) 4]))
        (by positivity)) hD

end ChaplyginBlowup.Acoustic
