import ChaplyginBlowup.ConjugatingSpatialDerivativeTrace

/-! Quantify the original fixed weight cost in the right-inverse
time estimate. The dependence on the order is at most quadratic. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem conjugatingSpatialDerivativeFactor_le_pow {a R : ℝ}
    (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (n : ℕ) :
    (2:ℝ)^n*(1+(2:ℝ)^(2*n)*(|a| * R⁻¹*(2:ℝ)^((n+1)^2))) ≤ (2:ℝ)^(4*(n+1)^2) := by
  let p := 2*n+(n+1)^2
  let X := (2:ℝ)^p
  have hX : 1 ≤ X := by
    simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le p)
  have hCoeff : |a| * R⁻¹ ≤ 2 := by
    calc
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hR) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; linarith only [ha]
  have hU : (2:ℝ)^(2*n)*(|a| * R⁻¹*(2:ℝ)^((n+1)^2)) ≤ 2*X := by
    calc
      _ = (|a| * R⁻¹)*X := by simp only [X,p,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (zero_le_one.trans hX)
  have hp : n+2+p ≤ 4*(n+1)^2 := by
    have hs : n+1 ≤ (n+1)^2 := by
      calc
        n+1 = (n+1)*1 := (Nat.mul_one _).symm
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_two (n+1)).symm
    dsimp only [p]
    omega
  calc
    _ ≤ (2:ℝ)^n*(1+2*X) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hU) (by positivity)
    _ ≤ (2:ℝ)^n*(4*X) := mul_le_mul_of_nonneg_left (by linarith only [hX]) (by positivity)
    _ = (2:ℝ)^(n+2+p) := by simp only [pow_add,X]; norm_num <;> ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

end ChaplyginBlowup.Acoustic
