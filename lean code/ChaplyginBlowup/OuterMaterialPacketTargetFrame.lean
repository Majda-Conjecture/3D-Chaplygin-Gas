import ChaplyginBlowup.OuterPositivePacketForwardGeometry
import ChaplyginBlowup.OuterRayFiniteFrameClock

/-! Recover the next coupling and tilt from the Eulerian covector and
amplitude of the same physical packet, and hence its next clock. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The next frame is measured using the existing exact parent's Eulerian
gradient at the target of the wave. Its two coefficients define the following
target delay before making the next correction. -/
def OuterMaterialPacketTargetFrame {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (u : Space → ℝ → Space) : Prop :=
  let t := parent.nextPacketTarget
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
    (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
  let p := unit ((velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (t,0)).adjoint m₀)
  let q := unit (u 0 (μ*t))
  let M := μ⁻¹ • fderiv ℝ (parent.flow.v t) 0
  let a := frameMatrix M p q 0 1
  let β := frameMatrix M p q 2 1/a
  let tNext := t+(outerFrameScale z (n+2)/Real.sqrt (β*a*outerShearSize z (n+1)))/μ
  ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,q⟫_ℝ = 0 ∧
    |a/parent.coupling-1| ≤ 22*(outerFrameScale z n ^ 4)⁻¹ ∧ a ∈ Icc (1/2) 2 ∧
    |Real.log a| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ ∧ β*(outerFrameScale z (n+1))^2 ∈ Icc (1/2) 2 ∧
    ⟪p,M p⟫_ℝ ≤ -(40*(μ*t-μ*parent.target))⁻¹ ∧
    t < tNext ∧ outerSlowWidth z (n+1)/(2*μ) ≤ tNext-t ∧ tNext-t ≤ 2*outerSlowWidth z (n+1)/μ

set_option maxHeartbeats 7000000 in
theorem IsOuterPacketForwardGeometry.target_frame_of_coupling_history
    {μ z R Bflow Cnext Bprev cost : ℝ} {k n : ℕ} {first : ExactOuterLayer μ z n}
    {next : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1))))}
    {F F₁ Z Z₁ : ℝ → ℝ} (geometry : IsOuterPacketForwardGeometry next Φ u D F F₁ Z Z₁)
    (wave : IsOuterPacketPhysicalWave next Φ
      (particleFlowActivationCovector (slowParticleMap μ Φ) (μ*next.target,0)
        (EulerPacketCrossProduct.cross next.normal next.amplitudeDirection)) u)
    (hμ : 0 < μ) (hz : 2 ≤ z) (hx : 12000 ≤ outerFrameScale z 0)
    (step : ExactOuterLayerUpdate k Bprev cost first next)
    (window : OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φ)
    (past : Fin (n+2) → ℝ) (start : past 0 = 1) (last : past (Fin.last (n+1)) = next.coupling)
    (ratios : ∀ i : Fin (n+1), |past i.succ/past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹) :
    OuterMaterialPacketTargetFrame next Φ u := by
  unfold OuterMaterialPacketTargetFrame
  intro t m₀ p q M a β tNext
  let st : Icc (0:ℝ) next.nextPacketStop :=
    ⟨t,(window.target_pos.trans window.advance).le,window.target_before_stop.le⟩
  have center := window.center_on_physical_particles hμ step
  have clock : D.targetTime/μ = t := by rw [geometry.target,mul_div_cancel_left₀ _ hμ.ne']
  have mat : D.M D.center D.targetTime = μ⁻¹ • fderiv ℝ (next.flow.v (D.targetTime/μ)) 0 := by
    rw [geometry.gradient,geometry.target]
    change slowParticleVelocityGradient μ next.flow Φ (μ*t,(D.center:Space)) = _
    rw [geometry.center]
    exact center.2 _ ⟨mul_nonneg hμ.le st.property.1,mul_le_mul_of_nonneg_left st.property.2 hμ.le⟩
  have read := (wave.1.2.2.2.2 st 0).2.2.2
  rw [(center.1 t st.property).1] at read
  have oldP : unit (D.r D.center D.targetTime) = p := by
    rw [geometry.ray,geometry.target]
    change unit (transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,(D.center:Space))) = _
    rw [geometry.center]
    exact congrArg unit read.symm
  have oldQ : unit (D.w D.center D.targetTime) = q := by
    rw [geometry.amplitude,geometry.target]
    change unit (u (D.center:Space) (μ*t)) = _
    rw [geometry.center]
  have stop : D.targetTime ≤ D.time D.H := by
    rw [geometry.target,geometry.stop]; exact mul_le_mul_of_nonneg_left st.property.2 hμ.le
  have hA : 0 < D.hchild := geometry.height ▸ Real.exp_pos _
  obtain ⟨_,frame,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval geometry.comparison hA
  obtain ⟨up,uq,perp,_⟩ := frame D.targetTime ⟨le_rfl,stop⟩
  have compression := Ray.PhysicalGeometryConclusion.target_compression_on_activation_clock geometry.comparison
  change ⟪unit (D.r D.center D.targetTime),D.M D.center D.targetTime (unit (D.r D.center D.targetTime))⟫_ℝ ≤ _ at compression
  rw [oldP,mat,clock,geometry.activation,geometry.target] at compression
  obtain ⟨_,_,relative,range,logarithm,angle,later,lower,upper⟩ := exact_outer_clock_from_central_ray
    geometry.comparison hμ hz hx next geometry.coupling geometry.angle geometry.target_scale geometry.error mat
    past start last ratios
  simp only [clock,oldP,oldQ] at up uq perp relative range logarithm angle later lower upper
  exact ⟨up,uq,perp,relative,range,logarithm,angle,compression,later,lower,upper⟩

end ChaplyginBlowup.Seed
