import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Closed flow regularity depends only on the physical paths and
velocity on the same closed cylinder, including both time faces. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

/-- An extension off the closed slab preserves the actual path and
Jacobian equations, with the same one-sided endpoint derivatives. -/
theorem ClosedSlabFlowRegularity.congr_closed
    {T : ℝ} {X v X' v' : SpaceTime → Space}
    (h : ClosedSlabFlowRegularity T X v)
    (sameX : EqOn X' X (Icc 0 T ×ˢ (univ : Set Space)))
    (sameV : EqOn v' v (Icc 0 T ×ˢ (univ : Set Space))) :
    ClosedSlabFlowRegularity T X' v' := by
  have jacX : EqOn (velocityJacobian X') (velocityJacobian X)
      (Icc 0 T ×ˢ (univ : Set Space)) := fun z hz =>
    congrArg (fun f : Space → Space => fderiv ℝ f z.2)
      (eq_spatial_slice_of_eqOn sameX hz.1)
  have jacV : EqOn (velocityJacobian v') (velocityJacobian v)
      (Icc 0 T ×ˢ (univ : Set Space)) := fun z hz =>
    congrArg (fun f : Space → Space => fderiv ℝ f z.2)
      (eq_spatial_slice_of_eqOn sameV hz.1)
  have pullback : EqOn (velocityJacobian v' ∘ flowLift X')
      (velocityJacobian v ∘ flowLift X) (Icc 0 T ×ˢ (univ : Set Space)) := by
    intro z hz
    simpa only [Function.comp_apply,flowLift,sameX hz] using
      jacV (show (z.1,X' z) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨hz.1,mem_univ _⟩)
  refine ⟨h.continuous_position.congr sameX,h.continuous_forward.congr jacX,
    h.continuous_gradient.congr pullback,?_,?_,fun t x =>
      (jacX (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)).symm ▸
        h.jacobian_isUnit t x⟩
  · intro t x
    have rate := (h.path_rate t x).congr_of_mem
      (fun s hs => sameX (show (s,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨hs,mem_univ _⟩)) t.property
    simpa only [sameX (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩),
      sameV (show ((t:ℝ),X (t,x)) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)] using rate
  · refine fun t x => ((h.jacobian_rate t x).congr_of_mem
      (fun s hs => jacX (show (s,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨hs,mem_univ _⟩))
      t.property).congr_deriv ?_
    exact (congrArg₂ (· * ·)
      (pullback (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩))
      (jacX (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩))).symm

end ChaplyginBlowup.Acoustic
