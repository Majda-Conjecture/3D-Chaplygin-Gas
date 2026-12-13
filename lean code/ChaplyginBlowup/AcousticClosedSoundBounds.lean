import ChaplyginBlowup.MomentumTime
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-! Sound and subsonic bounds extend from the open physical slab to
both original endpoints by continuity. -/

open Set

namespace ChaplyginBlowup.Acoustic

/-- The closed slab uses the same numerical sound and subsonic bounds. -/
theorem acoustic_sound_bounds_on_closedSlab {T alo ahi ν : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hB : ∀ t ∈ Ioo 0 T, ∀ x, alo ≤ c (t,x) ∧ c (t,x) ≤ ahi ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) :
    ∀ t ∈ Icc 0 T, ∀ x, alo ≤ c (t,x) ∧ c (t,x) ≤ ahi ∧ ‖v (t,x)‖ ≤ ν*c (t,x) := by
  intro t ht x
  let p (s : ℝ) : SpaceTime := ((projIcc 0 T hT.le s:ℝ),x)
  have hp : Continuous p := (continuous_subtype_val.comp continuous_projIcc).prodMk continuous_const
  have hpI (s : ℝ) : p s ∈ Icc 0 T ×ˢ (univ : Set Space) :=
    ⟨(projIcc 0 T hT.le s).property,mem_univ x⟩
  have hcp : Continuous (c ∘ p) := hc.comp_continuous hp hpI
  have hvp : Continuous (v ∘ p) := hv.comp_continuous hp hpI
  let A := {s : ℝ | alo ≤ c (p s) ∧ c (p s) ≤ ahi ∧ ‖v (p s)‖ ≤ ν*c (p s)}
  have hA : IsClosed A := (isClosed_le continuous_const hcp).inter
    ((isClosed_le hcp continuous_const).inter (isClosed_le hvp.norm (continuous_const.mul hcp)))
  have hIA : Ioo 0 T ⊆ A := by
    intro s hs
    simpa only [A,mem_setOf_eq,p,projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)] using hB s hs x
  have h := closure_minimal hIA hA
  rw [closure_Ioo hT.ne] at h
  simpa only [A,mem_setOf_eq,p,projIcc_of_mem hT.le ht] using h ht

end ChaplyginBlowup.Acoustic
