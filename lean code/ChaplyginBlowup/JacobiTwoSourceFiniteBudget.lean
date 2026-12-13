import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the two finite estimates, keeping the actual time factor
in the L² norm of the value source. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem finiteJacobi_twoSource_budget {P D F Q₀ Q₁ W₀ W₁ t θ : ℝ} {n a d₀ d₁ e₀ e₁ : ℕ}
    (hP : 2 ≤ P) (hθ : 0 ≤ θ) (ht₀ : 0 ≤ t) (ht : t ≤ P^a)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁) :
    let cost (d : ℕ) := P^(d*(n+2))*Real.exp ((d:ℝ)*θ)
    Q₀ ≤ P^d₀*F → W₀ ≤ P^e₀*F → Q₁ ≤ cost d₁*D → W₁ ≤ cost e₁*D →
    let low := d₀+e₀+a+1
    let high := d₁+e₁+a+1
    W₀ ≤ P^low*F ∧ W₁ ≤ cost high*D ∧
    Q₀+t*W₀ ≤ P^low*F ∧ Q₁+t*W₁ ≤ cost high*D := by
  intro cost hQ₀ hV₀ hQ₁ hV₁ low high
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  let z := P^(n+2)*Real.exp θ
  have hzP : P ≤ z :=
    (show P ≤ P^(n+2) by
      simpa only [pow_one] using (pow_le_pow_right₀ hP₁ (show 1 ≤ n+2 by omega))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hθ))
  have hz₁ := hP₁.trans hzP
  have hz₀ := hP₀.trans hzP
  have hz (j : ℕ) : cost j = z^j := by
    dsimp only [cost,z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (n+2) j]
  have hAdd {x : ℝ} {e : ℕ} {u v f : ℝ} (hx : 2 ≤ x) (hf : 0 ≤ f)
      (hu : u ≤ x^e*f) (hv : v ≤ x^e*f) : u+v ≤ x^(e+1)*f := calc
    _ ≤ x^e*f+x^e*f := add_le_add hu hv
    _ = 2*(x^e*f) := by ring
    _ ≤ x*(x^e*f) := mul_le_mul_of_nonneg_right hx (mul_nonneg (pow_nonneg (zero_le_two.trans hx) _) hf)
    _ = _ := by rw [pow_succ]; ring
  have hWb : t*W₀ ≤ P^(d₀+e₀+a)*F := by
    calc
      _ ≤ P^a*(P^e₀*F) := mul_le_mul ht hV₀ hW₀ (pow_nonneg hP₀ _)
      _ = P^(e₀+a)*F := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by omega)) hF
  have hWt : t*W₁ ≤ z^(d₁+e₁+a)*D := by
    rw [hz] at hV₁
    calc
      _ ≤ z^a*(z^e₁*D) := mul_le_mul (ht.trans (pow_le_pow_left₀ hP₀ hzP _)) hV₁ hW₁ (pow_nonneg hz₀ _)
      _ = z^(e₁+a)*D := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by omega)) hD
  refine ⟨hV₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [low]; omega)) hF),
    ?_,hAdd hP hF (hQ₀.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hP₁ (by omega)) hF)) hWb,?_⟩
  · rw [hz] at hV₁ ⊢
    exact hV₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [high]; omega)) hD)
  · rw [hz] at hQ₁ ⊢
    exact hAdd (hP.trans hzP) hD (hQ₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hz₁ (by omega)) hD)) hWt

end ChaplyginBlowup.Acoustic
