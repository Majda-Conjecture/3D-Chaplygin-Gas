import ChaplyginBlowup.SymmetricSlabGevreyWordNorm
import ChaplyginBlowup.SeedGevreyFromCoordinateJets
import Mathlib.Algebra.Order.Field.GeomSum

/-! A factorial bound on actual coordinate words yields a uniform bound on
each finite sum at a fixed smaller radius. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

theorem seedGevrey_coordinateWordSum_le {r R C : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hRadius : r*(3*R) ≤ 1/2)
    (N : ℕ) (a : List (Fin 3) → ℝ)
    (ha : ∀ l, a l ≤ C*R^l.length*(l.length.factorial:ℝ)^2) :
    (∑ m ∈ range (N+1), seedGevreyWeight r m * coordinateWordSum a m) ≤ 2*C := by
  have hSum (m : ℕ) : coordinateWordSum a m ≤
      (3:ℝ)^m*(C*R^m*(m.factorial:ℝ)^2) := by
    unfold coordinateWordSum
    calc
      _ ≤ ∑ _ : Fin m → Fin 3, C*R^m*(m.factorial:ℝ)^2 :=
        sum_le_sum fun j _ => by simpa only [List.length_ofFn] using ha (List.ofFn j)
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
  have hTerm (m : ℕ) : seedGevreyWeight r m * coordinateWordSum a m ≤ C*(1/2:ℝ)^m := by
    calc
      _ ≤ seedGevreyWeight r m*((3:ℝ)^m*(C*R^m*(m.factorial:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hSum m) (OpenAIWord.weight_pos hr m).le
      _ = C*(r*(3*R))^m := by
        rw [seedGevreyWeight,mul_pow,mul_pow]
        field_simp [OpenAIWord.factorial_cast_ne_zero m] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hr.le (mul_nonneg (by norm_num) hR)) hRadius _) hC
  have hGeom : (∑ m ∈ range (N+1), (1/2:ℝ)^m) ≤ 2 := by
    have hHalf : 0 ≤ (1/2:ℝ) := by norm_num
    have hOne : (1/2:ℝ) < 1 := by norm_num
    calc
      _ ≤ ∑' m : ℕ, (1/2:ℝ)^m :=
        (summable_geometric_of_lt_one hHalf hOne).sum_le_tsum _ (fun m _ => pow_nonneg hHalf m)
      _ = _ := by rw [tsum_geometric_of_lt_one hHalf hOne]; norm_num
  exact (sum_le_sum fun (m : ℕ) (_ : m ∈ range (N+1)) => hTerm m).trans (by
    rw [← mul_sum,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hGeom hC)

theorem seedWordPartial_le_of_factorial_growth {E : Type*} [NormedAddCommGroup E]
    {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C) (hRadius : r*(3*R) ≤ 1/2)
    (N : ℕ) (Y : List (Fin 3) → E)
    (hY : ∀ l, ‖Y l‖ ≤ C*R^l.length*(l.length.factorial:ℝ)^2) :
    seedWordPartial r N Y ≤ 2*C :=
  seedGevrey_coordinateWordSum_le hr hR hC hRadius N (fun l => ‖Y l‖) hY

theorem seedGevrey_succ_factor_le {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (n : ℕ) :
    C*R^(n+1)*((n+1).factorial:ℝ)^2 ≤ (C*(4*R))*(4*R)^n*(n.factorial:ℝ)^2 := by
  have hFact : ((n+1).factorial:ℝ)^2 ≤ 4*((4:ℝ)^n*(n.factorial:ℝ)^2) := by
    simpa only [Nat.add_comm 1 n,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using
      factorial_add_sq_le 1 n
  refine (mul_le_mul_of_nonneg_left hFact (mul_nonneg hC (pow_nonneg hR _))).trans_eq ?_
  simp only [pow_succ R,mul_pow]
  ring

/-- Only positive-order coefficients enter the principal commutator.
The shift by one derivative has a finite-factor cost independent of N. -/
theorem seedGevrey_shifted_coordinateWordSum_le {r R C : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hRadius : r*(3*(4*R)) ≤ 1/2)
    (N : ℕ) (a : List (Fin 3) → ℝ)
    (ha : ∀ l, l ≠ [] → a l ≤ C*R^l.length*(l.length.factorial:ℝ)^2) :
    (∑ m ∈ range (N+1), seedGevreyWeight r m * coordinateWordSum a (m+1)) ≤ 6*(C*(4*R)) := by
  have hS (i : Fin 3) : (∑ m ∈ range (N+1), seedGevreyWeight r m *
      coordinateWordSum (fun l => a (i::l)) m) ≤ 2*(C*(4*R)) := by
    apply seedGevrey_coordinateWordSum_le hr (mul_nonneg (by norm_num) hR)
      (mul_nonneg hC (mul_nonneg (by norm_num) hR)) hRadius
    intro l
    exact (ha (i::l) (List.cons_ne_nil _ _)).trans (seedGevrey_succ_factor_le hC hR l.length)
  calc
    _ = ∑ i : Fin 3, ∑ m ∈ range (N+1), seedGevreyWeight r m * coordinateWordSum (fun l => a (i::l)) m := by
      simp only [coordinateWordSum_succ,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _i : Fin 3, 2*(C*(4*R)) := sum_le_sum fun i _ => hS i
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

end ChaplyginBlowup.Seed
