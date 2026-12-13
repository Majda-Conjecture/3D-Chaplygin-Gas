import ChaplyginBlowup.ExactPacketParticleHistoryAction
import ChaplyginBlowup.FirstPacketNextParentOnActualWindow

/-! The first positive activation uses the same child, particle maps
and radii as the second prepared packet. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Joint particle data for the second packet, including the complete
one-ended history at the previous layer's target. -/
def FirstChildSecondPacketHistory {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (U Rold Bflow Cnext seedTime absolute budget : ℝ) : Prop :=
  let T := child.nextPacketStop
  let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  ∃ (Φ : ℝ → Space ≃ₜ Space) (D : ℝ),
    let X (w : SpaceTime) := Φ w.1 w.2
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    1 ≤ D ∧ Real.log D ≤ Bflow ∧ (∀ x, Φ 0 x = x) ∧
    ClosedSlabFlowRegularity T X (Function.uncurry child.flow.v) ∧
    ContDiffOn ℝ ∞ X slab ∧ ContDiffOn ℝ ∞ Y slab ∧
    (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ D ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ D) ∧
    FirstOuterScheduledPhysicalJets U Rold (outerFastScale z 1) child.flow Φ ∧
    (∀ R : ℝ, 1 ≤ R → NextPacketParentDerivativeClass T R (outerFastScale z 2) Cnext child.flow Φ) ∧
    SlowParticleHistoryAction μ (μ*child.target) seedTime absolute budget child.flow Φ

theorem FirstChildOnNextPacketWindow.particle_history
    {μ z S R Bflow Cnext seedTime absolute budget absPhys budgetPhys : ℝ} {child : ExactOuterLayer μ z 1}
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext)
    (physical : ExactPhysicalPacketCurvature (S/μ) absPhys budgetPhys child.flow)
    (curvature : SlowPacketHistoryCurvature μ S seedTime absolute budget child.flow)
    (hμ : 0 < μ) (seed : S ≤ seedTime) (small : budget ≤ 1) :
    FirstChildSecondPacketHistory child (S/μ) R Bflow Cnext seedTime absolute budget := by
  obtain ⟨positive,next,_lower,_upper,past,inside,_solves,_smooth,Φ,D,hD,logD,start,regular,smoothX,
    smoothY,jac,jets,classes⟩ := window
  exact ⟨Φ,D,hD,logD,start,regular,smoothX,smoothY,jac,jets,classes,
    curvature.particle_action physical hμ positive (next.le.trans past.le) inside.le seed small regular⟩

end ChaplyginBlowup.Seed
