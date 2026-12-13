import ChaplyginBlowup.ReciprocalDensityTaylorExtension

/-! One finite derivative bound for both parts of the composition
estimate of the actual reciprocal density. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Sobolev

theorem exists_reciprocalDensityExtension_taylor_bounds (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k reciprocalDensityExtension x‖ ≤ C) ∧
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ reciprocalDensityExtension) x‖ ≤ C) := by
  obtain ⟨A,hA,jet⟩ := exists_reciprocalDensityExtension_derivative_bound m
  obtain ⟨B,hB⟩ := reciprocalDensityExtension_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
    reciprocalDensityExtension_compact.norm
  refine ⟨max A B,hA.trans (le_max_left _ _),?_,fun k hk x => (jet k hk x).trans (le_max_left _ _)⟩
  intro k hk x
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (hB (mem_range_self x)).trans (le_max_right _ _)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (jet k ((Nat.le_succ k).trans hk) x).trans (le_max_left _ _)

end ChaplyginBlowup.Sobolev
