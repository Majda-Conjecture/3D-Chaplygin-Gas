import ChaplyginBlowup.ClosedSlabFlowEvolution

/-! Restrict the same particles, their rates and their invertible spatial
Jacobians to a shorter closed interval, including its right endpoint. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.on_shorter_window {T U : ℝ} {X v : SpaceTime → Space}
    (flow : ClosedSlabFlowRegularity U X v) (hTU : T ≤ U) : ClosedSlabFlowRegularity T X v := by
  let I := Icc (0:ℝ) T
  have sub : I ⊆ Icc 0 U := Icc_subset_Icc_right hTU
  have slab := Set.prod_mono sub (Subset.rfl : (univ : Set Space) ⊆ univ)
  exact ⟨flow.continuous_position.mono slab,flow.continuous_forward.mono slab,
    flow.continuous_gradient.mono slab,fun t x => (flow.path_rate ⟨t,sub t.property⟩ x).mono sub,
    fun t x => (flow.jacobian_rate ⟨t,sub t.property⟩ x).mono sub,
    fun t x => flow.jacobian_isUnit ⟨t,sub t.property⟩ x⟩

end ChaplyginBlowup.Acoustic
