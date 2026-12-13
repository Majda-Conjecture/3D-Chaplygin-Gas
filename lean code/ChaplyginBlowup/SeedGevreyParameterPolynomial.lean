import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! The explicit polynomial costs of the finite seed recursion give
one power bound on the entire parameter range starting at one. -/

noncomputable section

namespace ChaplyginBlowup.Seed

theorem exists_seedPolynomial_powerBound (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 1, p.eval x ≤ C*x^p.natDegree := by
  let I := Finset.range (p.natDegree+1)
  let C := 1+∑ i ∈ I, |p.coeff i|
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ I, |p.coeff i| * x^p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hx
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (pow_nonneg hx₀ _) (abs_nonneg _)
    _ = (∑ i ∈ I, |p.coeff i|)*x^p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hx₀ _)

end ChaplyginBlowup.Seed
