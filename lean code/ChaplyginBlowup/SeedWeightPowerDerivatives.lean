import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Derivatives of the real power used in the radial conjugating weight. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Seed

private theorem iteratedDeriv_rpow_at_pos (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y^α) x =
      (∏ k ∈ range n, (α-(k:ℝ)))*x^(α-(n:ℝ)) := by
  let S := Ioi (0:ℝ)
  have h : ∀ m, EqOn (iteratedDerivWithin m (fun y : ℝ => y^α) S)
      (fun y => (∏ k ∈ range m, (α-(k:ℝ)))*y^(α-(m:ℝ))) S := by
    intro m
    induction m with
    | zero => intro y hy; simp
    | succ m ih =>
      intro y hy
      have hy' : 0 < y := hy
      let a := ∏ k ∈ range m, (α-(k:ℝ))
      rw [iteratedDerivWithin_succ,derivWithin_congr ih (ih hy)]
      have hd : HasDerivWithinAt (fun u : ℝ => a*u^(α-(m:ℝ)))
          (a*((α-(m:ℝ))*y^(α-(m:ℝ)-1))) S y :=
        ((Real.hasDerivAt_rpow_const (p := α-(m:ℝ)) (Or.inl hy'.ne')).const_mul a).hasDerivWithinAt
      rw [hd.derivWithin ((uniqueDiffOn_Ioi 0) y hy),prod_range_succ,Nat.cast_succ,
        show α-((m:ℝ)+1) = α-(m:ℝ)-1 by ring]
      exact (mul_assoc _ _ _).symm
  exact (((iteratedDerivWithin_of_isOpen (f := fun y : ℝ => y^α) (n := n) isOpen_Ioi)
    (show x ∈ S from hx)).symm.trans (h n hx))

theorem norm_iteratedFDeriv_rpow_on_Icc_one_two {α x : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 1 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ => y^α) x‖ ≤ 2*(n.factorial:ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_rpow_at_pos α n hx₀,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  have hEach (k : ℕ) : |α-(k:ℝ)| ≤ (k:ℝ)+1 := by
    have hn : (0:ℝ) ≤ k := Nat.cast_nonneg k
    exact abs_le.mpr ⟨by linarith only [hα.1,hn],by linarith only [hα.2,hn]⟩
  have hFact (m : ℕ) : (∏ k ∈ range m, ((k:ℝ)+1)) = (m.factorial:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]
  have hc : |∏ k ∈ range n, (α-(k:ℝ))| ≤ (n.factorial:ℝ) := by
    rw [← hFact n,Finset.abs_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun k _ => hEach k)
  have hp : x^(α-(n:ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx.1 ((sub_le_self _ (Nat.cast_nonneg n)).trans hα.2)).trans
      (by simpa only [Real.rpow_one] using hx.2)
  exact (mul_le_mul hc hp (Real.rpow_nonneg hx₀.le _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

end ChaplyginBlowup.Seed
