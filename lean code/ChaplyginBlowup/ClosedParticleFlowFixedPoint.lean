import ChaplyginBlowup.ClosedSlabFlowEvolution

/-! A stationary spatial point has a stationary particle label on the
whole closed interval, including the two time faces. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

/-- Differentiate the inverse particle map along the trajectory reaching
the fixed point. At this trajectory's current time its velocity is zero. -/
theorem ClosedSlabFlowRegularity.fixed_particle_of_zero_velocity
    {T : ℝ} (hT : 0 < T) {Φ : ℝ → Space ≃ₜ Space} {v : SpaceTime → Space}
    (regular : ClosedSlabFlowRegularity T (fun w => Φ w.1 w.2) v)
    (inverseSmooth : DifferentiableOn ℝ (fun w : SpaceTime => (Φ w.1).symm w.2)
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (x : Space) (start : Φ 0 x = x) (zero : ∀ t ∈ Icc (0:ℝ) T, v (t,x) = 0) :
    ∀ t ∈ Icc (0:ℝ) T, Φ t x = x ∧ (Φ t).symm x = x := by
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  have rate (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s => (Φ s).symm x) 0 I t := by
    let a := (Φ t).symm x
    let P (s : ℝ) : SpaceTime := (s,Φ s a)
    have atPoint : P t = (t,x) := Prod.ext rfl ((Φ t).apply_symm_apply x)
    have path := regular.path_rate ⟨t,ht⟩ a
    change HasDerivWithinAt (fun s => Φ s a) (v (P t)) I t at path
    rw [atPoint,zero t ht] at path
    have dP : HasDerivWithinAt P (1,0) I t := (hasDerivAt_id t).hasDerivWithinAt.prodMk path
    let DY := fderivWithin ℝ Y slab (t,x)
    have differentiate : HasFDerivWithinAt Y DY slab (t,x) := (inverseSmooth (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
    have along : HasDerivWithinAt (Y ∘ P) (DY (1,0)) I t :=
      (show HasFDerivWithinAt Y DY slab (P t) by rwa [atPoint]).comp_hasDerivWithinAt t dP (fun s hs => ⟨hs,mem_univ _⟩)
    have constant : HasDerivWithinAt (Y ∘ P) 0 I t :=
      (hasDerivWithinAt_const t I a).congr (fun s _ => (Φ s).symm_apply_apply a) ((Φ t).symm_apply_apply a)
    have unique := uniqueDiffOn_Icc hT t ht
    have value := (along.derivWithin unique).symm.trans (constant.derivWithin unique)
    have straight : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t I x)
    exact (differentiate.comp_hasDerivWithinAt t straight (show MapsTo (fun s : ℝ => (s,x)) I slab from fun s hs => ⟨hs,mem_univ x⟩)).congr_deriv value
  have initial : (Φ 0).symm x = x := (Φ 0).injective (by rw [(Φ 0).apply_symm_apply,start])
  intro t ht
  have inv := constant_of_has_deriv_right_zero (fun s hs => (rate s hs).continuousWithinAt)
    (fun s hs => (rate s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht
  have same : (Φ t).symm x = x := inv.trans initial
  exact ⟨(congrArg (Φ t) same.symm).trans ((Φ t).apply_symm_apply x),same⟩

end ChaplyginBlowup.Acoustic
