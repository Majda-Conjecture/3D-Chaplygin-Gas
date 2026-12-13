import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Put the finitely many time grades of a profile at one derivative
radius and one exponent before the next recursion step. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem profile_weight_uniform_of_timeGrades (N : ℕ) (H A r : ℕ → ℝ)
    (hH : ∀ j ≤ N, 0 ≤ H j) (hA : ∀ j ≤ N, 0 ≤ A j) (hr : ∀ j ≤ N, 0 ≤ r j) :
    let D := ∑ j ∈ range (N+1), H j
    let A' := ∑ j ∈ range (N+1), A j
    let r' := 1+∑ j ∈ range (N+1), r j
    0 ≤ D ∧ 0 ≤ A' ∧ 1 ≤ r' ∧
      ∀ j ≤ N, ∀ m, H j*weight m (A j) (r j) ≤ D*weight (m+j) A' r' := by
  intro D A' r'
  have hSumNonneg (F : ℕ → ℝ) (hF : ∀ j ≤ N, 0 ≤ F j) : 0 ≤ ∑ j ∈ range (N+1), F j :=
    sum_nonneg fun j hj => hF j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hSingle (F : ℕ → ℝ) (hF : ∀ j ≤ N, 0 ≤ F j) {j : ℕ} (hj : j ≤ N) :
      F j ≤ ∑ i ∈ range (N+1), F i :=
    single_le_sum (fun i hi => hF i (Nat.le_of_lt_succ (mem_range.mp hi))) (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hD : 0 ≤ D := hSumNonneg H hH
  have hA' : 0 ≤ A' := hSumNonneg A hA
  have hr' : 1 ≤ r' := le_add_of_nonneg_right (hSumNonneg r hr)
  refine ⟨hD,hA',hr',?_⟩
  intro j hj m
  have hR : r j ≤ r' := (hSingle r hr hj).trans (le_add_of_nonneg_left zero_le_one)
  have hA0 : A j ≤ A' := hSingle A hA hj
  have hW : weight m (A j) (r j) ≤ weight m A' r' := by
    have hR₀ := hr j hj
    unfold weight
    gcongr
  exact (mul_le_mul (hSingle H hH hj) hW (by unfold weight; have := hr j hj; positivity) hD).trans
    (mul_le_mul_of_nonneg_left (weight_mono_order hA' hr' (Nat.le_add_right m j)) hD)

end ChaplyginBlowup.Acoustic
