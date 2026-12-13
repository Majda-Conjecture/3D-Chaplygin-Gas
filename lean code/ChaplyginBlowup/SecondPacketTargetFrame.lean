import ChaplyginBlowup.OuterRayFiniteFrameClock
import ChaplyginBlowup.RayPhysicalNextFrame
import ChaplyginBlowup.SecondPacketActualForwardGeometry
import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.FirstChildSecondHistoryGradient

/-! Read the next central frame from the literal second wave and the
certified first parent's gradient at the actual second target. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame EulerPacketNormalizedPrimary

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
theorem FirstChildSecondCenterData.second_target_ray_identity
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ)
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime) :
    let t := child.nextPacketTarget
    let I := Icc (0:ℝ) child.nextPacketStop
    let s : I := ⟨t,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
    let ℓ := Real.exp (-8*z^2)
    let X := slowParticleMap μ Φ
    let m₀ := particleFlowActivationCovector X (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∀ {u : Space → ℝ → Space} {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)}
      {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    D.targetTime = μ*t ∧
      D.M D.center D.targetTime = μ⁻¹ • fderiv ℝ (child.flow.v t) 0 ∧
      D.r D.center D.targetTime = normal (s,0) ∧ D.w D.center D.targetTime = u 0 (μ*s) := by
  intro t I s ℓ X m₀ Y normal u D F F₁ Z Z₁ data
  obtain ⟨origin,_,_,target,_,_,_,_,_,_,_,_,matrix,covector,amp,_,_⟩ := data
  refine ⟨target,?_,?_,?_⟩
  · rw [matrix]
    change slowParticleVelocityGradient μ child.flow Φ (D.targetTime,(D.center:Space)) = _
    rw [slowParticleVelocityGradient_eq_scaled,target,origin,mul_div_cancel_left₀ _ hμ.ne']
    change μ⁻¹ • fderiv ℝ (child.flow.v t) (Φ s 0) = _
    rw [(center.2.2.1 s s.property).1]
  · rw [covector]
    change transportedPhaseCovector X m₀ (D.targetTime,(D.center:Space)) = _
    rw [target,origin]
    have read := ((center.profile_particles.actual_material_phase hμ window).2.2.2.2 s 0).2.2.2
    rw [(center.2.2.1 s s.property).1] at read
    exact read.symm
  · rw [amp]
    change u (D.center:Space) D.targetTime = _
    rw [target,origin]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 25000000 in
theorem FirstChildSecondCenterData.second_target_frame
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (hz : 2 ≤ z) (hx : 12000 ≤ outerFrameScale z 0)
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ)
    (firstRatio : |child.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹) :
    let t := child.nextPacketTarget
    let I := Icc (0:ℝ) child.nextPacketStop
    let s : I := ⟨t,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
    let ℓ := Real.exp (-8*z^2)
    let X := slowParticleMap μ Φ
    let m₀ := particleFlowActivationCovector X (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∀ {u : Space → ℝ → Space} {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)}
      {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let M := μ⁻¹ • fderiv ℝ (child.flow.v t) 0
    let p := unit (normal (s,0))
    let q := unit (u 0 (μ*s))
    let a := frameMatrix M p q 0 1
    let β := frameMatrix M p q 2 1/a
    ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,q⟫_ℝ = 0 ∧
      a = D.nextCoupling ∧ β = D.nextTilt ∧
      |a/child.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹ ∧
      a ∈ Icc (1/2) 2 ∧ |Real.log a| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ ∧
      β*(outerFrameScale z 2)^2 ∈ Icc (1/2) 2 := by
  intro t I s ℓ X m₀ Y normal u D F F₁ Z Z₁ data M p q a β
  obtain ⟨target,matrixAt,angle,direction⟩ := center.second_target_ray_identity hμ window data
  obtain ⟨_,_,_,_,horizon,_,height,oldA,sigma,_,scale,_,_,_,_,small,geom⟩ := data
  have stop : D.targetTime ≤ D.time D.H := by
    rw [target,horizon]
    exact mul_le_mul_of_nonneg_left s.property.2 hμ.le
  have time : D.targetTime/μ = t := by rw [target,mul_div_cancel_left₀ _ hμ.ne']
  have oldGradient : D.M D.center D.targetTime = μ⁻¹ • fderiv ℝ (child.flow.v (D.targetTime/μ)) 0 := by
    rw [time]
    exact matrixAt
  have hHeight : 0 < D.hchild := by rw [height]; exact Real.exp_pos _
  obtain ⟨_,field,_,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval geom hHeight
  obtain ⟨np,nq,perp,_⟩ := field D.targetTime ⟨le_rfl,stop⟩
  let past (i : Fin 2) := if i = 0 then (1:ℝ) else child.coupling
  have first : past 0 = 1 := by simp [past]
  have last : past (Fin.last 1) = child.coupling := by simp [past,Fin.last]
  have ratio (i : Fin 1) : |past i.succ/past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹ := by
    fin_cases i
    simpa [past] using firstRatio
  obtain ⟨ha,hβ,relative,range,logRange,tilt,_⟩ := exact_outer_clock_from_central_ray geom hμ hz hx child
    oldA sigma scale small oldGradient past first last ratio
  have Pa : unit (D.r D.center D.targetTime) = p := by rw [angle]
  have Qa : unit (D.w D.center D.targetTime) = q := by rw [direction]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Pa] using np
  · simpa only [Qa] using nq
  · simpa only [Pa,Qa] using perp
  · simpa only [time,Pa,Qa] using ha
  · simpa only [time,Pa,Qa] using hβ
  · simpa only [time,Pa,Qa] using relative
  · simpa only [time,Pa,Qa] using range
  · simpa only [time,Pa,Qa] using logRange
  · simpa only [time,Pa,Qa] using tilt

end ChaplyginBlowup.Seed
