import ChaplyginBlowup.Equation

/-! The next packet uses the exact parent's solution on a shorter interval. -/

open Set
open scoped ContDiff

namespace ChaplyginBlowup

theorem SolvesOn.restrict_time {u : Flow} {T U : ℝ} (solution : SolvesOn u T)
    (hU : 0 < U) (hUT : U ≤ T) : SolvesOn u U := by
  have hi : Ico (0:ℝ) U ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_le hUT⟩
  have hs : Ico (0:ℝ) U ×ˢ (univ : Set Space) ⊆ Ico 0 T ×ˢ (univ : Set Space) :=
    prod_mono hi Subset.rfl
  exact ⟨hU,solution.smoothV.mono hs,solution.smoothRho.mono hs,
    fun t ht => solution.positiveRho t (hi ht),fun t ht => solution.mass t (hi ht),
    fun t ht => solution.momentum t (hi ht)⟩

end ChaplyginBlowup
