import ChaplyginBlowup.SecondPacketClosedInverseBackground
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! An open collar for the inverse, agreeing with the selected exact
first child's actual particle maps throughout the second packet window. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 13500 in
set_option maxHeartbeats 18000000 in
/-- The collar construction preserves both physical particle maps and
all of their closed derivative words. It also keeps the original
low forward and inverse distortion bounds. -/
theorem FirstChildSecondCenterData.exists_closed_inverse_flow
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime) :
    let T := child.nextPacketStop
    let hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let c₀ (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let v₀ := Function.uncurry child.flow.v
    let X₀ (w : SpaceTime) := Φ w.1 w.2
    let Y₀ (w : SpaceTime) := (Φ w.1).symm w.2
    ∀ (A : ClosedSoundVelocityRepresentatives hT (1/2) c₀ v₀),
    let e := min A.η (T/8)
    let O := Ioo (-e) (T+e) ×ˢ (univ : Set Space)
    let V := Ioo (-A.η) (T+A.η) ×ˢ (univ : Set Space)
    0 < e ∧ IsOpen O ∧ S ⊆ O ∧
    ∃ (Ψ : ℝ → Space ≃ₜ Space) (K : ℝ),
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Ψ w.1).symm w.2
      1 ≤ K ∧ Real.log K ≤ Bflow ∧ EqOn Ψ Φ I ∧ Continuous X ∧ Continuous Y ∧
      ContDiffOn ℝ 2 X O ∧ ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      MapsTo (flowLift X) O V ∧ EqOn (directional (1,0) X) (A.V ∘ flowLift X) O ∧
      (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X A.V ∧
      (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) ∧
      (∀ t : I,
        eLpNorm (fderiv ℝ (fun x => X (t,x))) ⊤ volume ≤ ENNReal.ofReal K ∧
        eLpNorm (fderiv ℝ (fun x => Y (t,x))) ⊤ volume ≤ ENNReal.ofReal K) ∧
      ∀ l : List SpaceTime,
        EqOn (orderedDerivativeWithin S l X) (orderedDerivativeWithin S l X₀) S ∧
        EqOn (orderedDerivativeWithin S l Y) (orderedDerivativeWithin S l Y₀) S := by
  intro T hT I S c₀ v₀ X₀ Y₀ A e O V
  obtain ⟨K,hK,logK,initial,regular,_sx,_sy,control,_⟩ := center.1
  obtain ⟨he,hO,hSlab,Ψ,same,cX,cY,joint,sX,sY,maps,ode,start,_rate⟩ :=
    A.exists_same_closed_particle_flow Φ initial regular.path_rate
  have sameX : EqOn (fun w : SpaceTime => Ψ w.1 w.2) X₀ S := fun w hw =>
    congrArg (fun f : Space ≃ₜ Space => f w.2) (same hw.1)
  have sameY : EqOn (fun w : SpaceTime => (Ψ w.1).symm w.2) Y₀ S := fun w hw =>
    congrArg (fun f : Space ≃ₜ Space => f.symm w.2) (same hw.1)
  have distortion (t : I) (x : Space) :
      ‖velocityJacobian (fun w : SpaceTime => Ψ w.1 w.2) (t,x)‖ ≤ K ∧
      ‖inverseFlowJacobian (fun w : SpaceTime => Ψ w.1 w.2) (t,x)‖ ≤ K := by
    simpa only [inverseFlowJacobian,velocityJacobian,same t.property] using control t x
  have slice {F : SpaceTime → Space} (hs : ContDiffOn ℝ ∞ F S) (t : I) :
      ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  exact ⟨he,hO,hSlab,Ψ,K,hK,logK,same,cX,cY,joint,sX,sY,maps,ode,start,
    regular.congr_closed sameX A.velocity_agree,distortion,
    forward_inverse_essSup_of_flowJacobian_bounds Ψ
      (fun t => (slice sX t).differentiable (by simp))
      (fun t => (slice sY t).differentiable (by simp)) distortion,
    fun l => ⟨orderedDerivativeWithin_congr_eqOn sameX l,
      orderedDerivativeWithin_congr_eqOn sameY l⟩⟩

end ChaplyginBlowup.Seed
