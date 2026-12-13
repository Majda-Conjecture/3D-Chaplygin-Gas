import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.ClosedSlabMaterialPhase

/-! The actual phase uses the same pulled-back normal as the normalized
history, on the same first-child particle maps. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem CenteredPacketProfileParticles.actual_material_phase
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X := slowParticleMap μ Φ
    let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
    let m₀ := particleFlowActivationCovector X (μ*child.target,0) n
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
    let m (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ m slab ∧
    EqOn (fun z => fderivWithin ℝ φ slab z (1,child.flow.v z.1 z.2)) 0 slab ∧
    (∀ w ∈ slab, m w ≠ 0) ∧
    ∀ (t : I) (a : Space),
      φ (t,0) = 0 ∧ φ (t,Φ t a) = innerSL ℝ m₀ a ∧
      HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,a))) a ∧
      m (t,Φ t a) = transportedPhaseCovector X m₀ (μ*t,a) := by
  intro T I slab X n m₀ Y φ m
  obtain ⟨_,_,_,_,regular,smoothX,smoothY,_,_,_,_,_,history⟩ := center.ray
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hn : m₀ ≠ 0 := by obtain ⟨_,_,_,_,_,hn,_⟩ := history; exact hn
  obtain ⟨phase,normal,label,dφ,read,material,nonzero⟩ :=
    regular.material_phase_on_closed_slab Φ hT smoothX smoothY m₀
  refine ⟨phase,normal,material,nonzero hn,?_⟩
  intro t a
  have atOrigin : φ (t,0) = 0 := by
    change innerSL ℝ m₀ ((Φ t).symm 0) = 0
    rw [(center.origin t t.property).2,map_zero]
  have time : (μ*(t:ℝ))/μ = t := by field_simp [hμ.ne']
  have sameJac : velocityJacobian X (μ*t,a) =
      velocityJacobian (fun w => Φ w.1 w.2) (t,a) := by
    change fderiv ℝ (fun x => Φ ((μ*(t:ℝ))/μ) x) a = _
    rw [time]
    rfl
  refine ⟨atOrigin,label t a,dφ t a,(read t a).trans ?_⟩
  simp only [transportedPhaseCovector,inverseFlowJacobian,sameJac]

abbrev FirstChildSecondCenterData.actual_material_phase
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.actual_material_phase μ z U R Bflow Cnext seedTime absolute budget child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
