import ChaplyginBlowup.SecondPacketActualSmoothAmplitude
import ChaplyginBlowup.SecondPacketActualForwardGeometry
import ChaplyginBlowup.LeadingAmplitudeLiteralEulerian

/-! The literal second packet uses the actual inverse particles, phase,
uncut closed amplitude, and normalization from the same forward geometry. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

set_option maxRecDepth 15500 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 24000000 in
theorem CenteredPacketProfileParticles.literal_second_packet_amplitude
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let L := μ*child.target
    let ℓ := Real.exp (-8*z^2)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let X (w : SpaceTime) := Φ w.1 w.2
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
    let b (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    let v := Function.uncurry child.flow.v
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let a (w : SpaceTime) :=
      (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
    0 < D.amplitude ∧
    D.amplitude*(‖b (child.nextPacketTarget,0)‖*‖u 0 (μ*child.nextPacketTarget)‖) = ℓ*outerShearSize z 2 ∧
    ContDiffOn ℝ ∞ a slab ∧ ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ b slab ∧
    EqOn (fun w => fderivWithin ℝ φ slab w (1,v w)) 0 slab ∧
    (∀ w ∈ slab, b w ≠ 0 ∧ ⟪b w,a w⟫_ℝ = 0) ∧
    (∀ w ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space),
      materialDerivative v a w = amplitudeRhs (velocityJacobian v w) (b w) (a w)) ∧
    (∀ t ∈ I, ∀ y, a (t,X (t,y)) =
      (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ y) • u y (μ*t)) ∧
    ∀ t ∈ I, tsupport (fun x => a (t,x)) ⊆
      (Φ t : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2) := by
  intro T I slab L ℓ m₀ X Y φ b v hL hn ξ u hu D F F₁ Z Z₁ geometry a
  have tPos : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have lPos : 0 < ℓ := Real.exp_pos _
  obtain ⟨origin,_t₀,_interval,targ,_end,radius,height,_coupling,_σ,_ε,_y,_Θ,_M,readRay,readAmp,_small,g⟩ := geometry
  obtain ⟨φS,bS,transport,bNZ,phase⟩ := center.actual_material_phase hμ window
  obtain ⟨smooth,actual⟩ := center.smooth_second_packet_amplitude hμ window hu
  obtain ⟨_,_,_,_,regular,_,invSmooth,_,_,_,_,_,_⟩ := center.ray
  let w (y : Space) (t : ℝ) := u y (μ*t)
  have physNormal (t : I) (y : Space) :
      transportedPhaseCovector X m₀ (t,y) =
        transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,y) := by
    have jac : velocityJacobian X (t,y) = velocityJacobian (slowParticleMap μ Φ) (μ*t,y) := by
      change fderiv ℝ (fun q => Φ t q) y = fderiv ℝ (fun q => Φ ((μ*(t:ℝ))/μ) q) y
      rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
    simp only [transportedPhaseCovector,inverseFlowJacobian,jac]
  have cov (y : Space) (_ : y ∈ (univ : Set Space)) (t : ℝ) (ht : t ∈ I) :
      b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y) :=
    (actual y ⟨t,ht⟩).1.trans (physNormal ⟨t,ht⟩ y).symm
  have rate (y : Space) (hy : y ∈ (univ : Set Space)) (t : ℝ) (ht : t ∈ I) :
      ⟪b (t,X (t,y)),w y t⟫_ℝ = 0 ∧
        HasDerivWithinAt (w y)
          (amplitudeRhs (velocityJacobian v (t,X (t,y))) (transportedPhaseCovector X m₀ (t,y)) (w y t)) I t := by
    rw [← cov y hy t ht]
    exact (actual y ⟨t,ht⟩).2
  obtain ⟨aS,tan,eq,support,along,_parity⟩ :=
    leadingAmplitude_eulerian_manuscriptCutoff_of_actualRay (α := D.amplitude) (μ := μ) tPos lPos
      isOpen_univ (subset_univ _) X Y v b w regular invSmooth smooth
      (fun t _ y => (Φ t).symm_apply_apply y) (fun t _ x => (Φ t).apply_symm_apply x) cov rate
  let tStar : I := ⟨child.nextPacketTarget,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
  have targetSize : D.targetSize = ‖b (child.nextPacketTarget,0)‖*‖u 0 (μ*child.nextPacketTarget)‖ := by
    change ‖D.r D.center D.targetTime‖*‖D.w D.center D.targetTime‖ = _
    rw [readRay,readAmp,targ]
    change ‖transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*tStar,(D.center:Space))‖*
      ‖u (D.center:Space) (μ*tStar)‖ = _
    rw [origin,← (actual 0 tStar).1]
    change ‖b (tStar,Φ tStar 0)‖*‖u 0 (μ*tStar)‖ = _
    rw [(center.origin tStar tStar.property).1]
  have size := g.amplitude_normalization
  have gain : 0 < D.δ*D.hchild := by
    rw [radius,height]
    exact mul_pos lPos (Real.exp_pos (z^2))
  have positive : 0 < D.amplitude :=
    pos_of_mul_pos_left (by rw [size]; exact gain) g.target_positive.le
  rw [targetSize,radius,height] at size
  refine ⟨positive,size,aS,φS,bS,transport,fun p hp => ⟨bNZ p hp,tan p hp⟩,eq,along,?_⟩
  intro t ht
  apply closure_minimal _ (((Φ t).isClosed_image).2 Metric.isClosed_closedBall)
  intro x hx
  let label := (Φ t).symm x
  have pre : Φ t label = x := (Φ t).apply_symm_apply x
  have labelSmall : label ∈ Metric.closedBall (0:Space) (3*ℓ/8) := by
    by_contra h
    apply hx
    have hz := support t ht label h
    change a (t,Φ t label) = 0 at hz
    rwa [pre] at hz
  refine ⟨label,?_,pre⟩
  exact Metric.closedBall_subset_closedBall (by linarith only [lPos]) labelSmall

abbrev FirstChildSecondCenterData.literal_second_packet_amplitude
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.literal_second_packet_amplitude μ z U R Bflow Cnext seedTime absolute budget CH child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
