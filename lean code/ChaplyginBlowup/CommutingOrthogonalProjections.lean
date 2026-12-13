import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The actual projection onto the intersection of two commuting constraints. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Commuting orthogonal projections compose to the orthogonal projection
onto their common range. -/
theorem starProjection_inf_eq_comp (U V : Submodule ℝ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [(U ⊓ V).HasOrthogonalProjection]
    (hComm : ∀ x : H, U.starProjection (V.starProjection x) = V.starProjection (U.starProjection x)) :
    (U ⊓ V).starProjection = U.starProjection.comp V.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  change (U ⊓ V).starProjection x = U.starProjection (V.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨U.starProjection_apply_mem _,?_⟩
    rw [hComm]
    exact V.starProjection_apply_mem _
  · intro y hy
    have hE : x - U.starProjection (V.starProjection x) =
        (x - V.starProjection x) + (V.starProjection x - U.starProjection (V.starProjection x)) := by
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hE, inner_add_left, V.starProjection_inner_eq_zero x y hy.2,
      U.starProjection_inner_eq_zero (V.starProjection x) y hy.1, add_zero]

end ChaplyginBlowup.Variational
