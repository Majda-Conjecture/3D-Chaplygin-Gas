import ChaplyginBlowup.ClosedRepresentativeParticleFlow
import ChaplyginBlowup.ClosedSlabFlowCongruence
import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow

/-! The same first physical ray supplies the inverse flow on an open
time collar. All closed flow jets and the original distortion budget remain. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The inverse uses an extension of the actual ray, with exactly the
same forward and inverse maps, closed jets and low flow constant. -/
theorem FirstOuterRayPhysicalFlow.exists_inverse_flow_on_same_parent
    {μ S ℓ K m : ℝ} {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (A : ClosedSoundVelocityRepresentatives ray.time_pos m c v) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let e := min A.η (T/8)
    let O := Ioo (-e) (T+e) ×ˢ (univ : Set Space)
    let U := Ioo (-A.η) (T+A.η) ×ˢ (univ : Set Space)
    let X₀ (w : SpaceTime) := ray.maps w.1 w.2
    let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
    0 < e ∧ IsOpen O ∧ slab ⊆ O ∧
    ∃ Ψ : ℝ → Space ≃ₜ Space,
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Ψ w.1).symm w.2
      EqOn Ψ ray.maps I ∧ Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧
      ContDiffOn ℝ ∞ X slab ∧ ContDiffOn ℝ ∞ Y slab ∧
      MapsTo (flowLift X) O U ∧ EqOn (directional (1,0) X) (A.V ∘ flowLift X) O ∧
      (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X A.V ∧
      (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) ∧
      (∀ t : I,
        eLpNorm (fderiv ℝ (fun x => X (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K ∧
        eLpNorm (fderiv ℝ (fun x => Y (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) ∧
      ∀ l : List SpaceTime,
        EqOn (orderedDerivativeWithin slab l X) (orderedDerivativeWithin slab l X₀) slab ∧
        EqOn (orderedDerivativeWithin slab l Y) (orderedDerivativeWithin slab l Y₀) slab := by
  intro T I slab e O U X₀ Y₀
  obtain ⟨he,hO,hSlab,Ψ,same,cX,cY,joint,sX,sY,maps,ode,start,_rate⟩ :=
    A.exists_same_closed_particle_flow ray.maps ray.initial ray.regular.path_rate
  have sameX : EqOn (fun w : SpaceTime => Ψ w.1 w.2) X₀ slab := fun w hw =>
    congrArg (fun f : Space ≃ₜ Space => f w.2) (same hw.1)
  have sameY : EqOn (fun w : SpaceTime => (Ψ w.1).symm w.2) Y₀ slab := fun w hw =>
    congrArg (fun f : Space ≃ₜ Space => f.symm w.2) (same hw.1)
  have distortion (t : I) (x : Space) :
      ‖velocityJacobian (fun w : SpaceTime => Ψ w.1 w.2) (t,x)‖ ≤ K ∧
      ‖inverseFlowJacobian (fun w : SpaceTime => Ψ w.1 w.2) (t,x)‖ ≤ K := by
    simpa only [inverseFlowJacobian,velocityJacobian,same t.property] using ray.distortion t x
  have slice {F : SpaceTime → Space} (hs : ContDiffOn ℝ ∞ F slab) (t : I) :
      ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  exact ⟨he,hO,hSlab,Ψ,same,cX,cY,joint,sX,sY,maps,ode,start,
    ray.regular.congr_closed sameX A.velocity_agree,distortion,
    forward_inverse_essSup_of_flowJacobian_bounds Ψ
      (fun t => (slice sX t).differentiable (by simp))
      (fun t => (slice sY t).differentiable (by simp)) distortion,
    fun l => ⟨orderedDerivativeWithin_congr_eqOn sameX l,
      orderedDerivativeWithin_congr_eqOn sameY l⟩⟩

end ChaplyginBlowup.Seed
