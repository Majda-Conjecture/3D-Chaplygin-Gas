import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Absorb the finite polynomial losses of a selected profile into the
single spatial-angular order constant, uniformly for X ≥ 2. -/
namespace ChaplyginBlowup.Seed
open Polynomial

private theorem polynomial_on_seed_scales (P : ℝ[X]) :
    ∃ k : ℕ, ∀ x : ℝ, 2 ≤ x → |P.eval x| ≤ x^k := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    refine ⟨max p q+1,?_⟩
    intro x hx
    have hx₁ := (by norm_num : (1:ℝ) ≤ 2).trans hx
    have ha := (hp x hx).trans (pow_le_pow_right₀ hx₁ (le_max_left p q))
    have hb := (hq x hx).trans (pow_le_pow_right₀ hx₁ (le_max_right p q))
    rw [eval_add,pow_succ]
    calc
      _ ≤ |P.eval x|+|Q.eval x| := abs_add_le _ _
      _ ≤ x^(max p q)*2 := by linarith only [ha,hb]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans hx₁) _)
  | monomial m a =>
    obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
    refine ⟨q+m,?_⟩
    intro x hx
    have hx₀ := (by norm_num : (0:ℝ) ≤ 2).trans hx
    rw [eval_monomial,abs_mul,abs_of_nonneg (pow_nonneg hx₀ _),pow_add]
    exact mul_le_mul_of_nonneg_right (hq.le.trans (pow_le_pow_left₀ (by norm_num) hx _)) (pow_nonneg hx₀ _)

theorem polynomial_mixed_order_bound (A B R : ℝ[X]) :
    ∃ k : ℕ, ∀ x ≥ (2:ℝ), ∀ i j : ℕ,
      (|A.eval x| * |B.eval x|^j*(j.factorial:ℝ)^2)*|R.eval x|^i*(i.factorial:ℝ)^2 ≤
        x^(k*(i+j+1))*((i+j).factorial:ℝ)^2 := by
  obtain ⟨a,ha⟩ := polynomial_on_seed_scales A
  obtain ⟨b,hb⟩ := polynomial_on_seed_scales B
  obtain ⟨r,hr⟩ := polynomial_on_seed_scales R
  let k := max a (max b r)
  refine ⟨k,?_⟩
  intro x hx i j
  have hx₁ := (by norm_num : (1:ℝ) ≤ 2).trans hx
  have hx₀ := zero_le_one.trans hx₁
  have hA := (ha x hx).trans (pow_le_pow_right₀ hx₁ (le_max_left a (max b r)))
  have hB := (hb x hx).trans (pow_le_pow_right₀ hx₁ ((le_max_left b r).trans (le_max_right a _)))
  have hR := (hr x hx).trans (pow_le_pow_right₀ hx₁ ((le_max_right b r).trans (le_max_right a _)))
  have hF : (j.factorial:ℝ)^2*(i.factorial:ℝ)^2 ≤ ((i+j).factorial:ℝ)^2 := by
    rw [mul_comm,← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  calc
    _ ≤ ((x^k)*(x^k)^j*(j.factorial:ℝ)^2)*(x^k)^i*(i.factorial:ℝ)^2 := by gcongr
    _ = x^(k*(i+j+1))*((j.factorial:ℝ)^2*(i.factorial:ℝ)^2) := by rw [pow_mul]; simp only [pow_add,pow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (pow_nonneg hx₀ _)

end ChaplyginBlowup.Seed
