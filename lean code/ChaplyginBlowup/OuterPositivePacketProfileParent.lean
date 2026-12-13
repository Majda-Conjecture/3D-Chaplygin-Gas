import ChaplyginBlowup.OuterPositivePacketForwardGeometry
import ChaplyginBlowup.SelectedFirstChildSecondPacketRayHistory
import ChaplyginBlowup.SecondPacketLiteralReflection

/-! A positive parent's physical fields, activation time and chosen particles
are unchanged when the finite profile estimates use its local fast scale. -/

noncomputable section
open Set Filter InnerProductSpace EulerPacketMovingFrame
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Write the positive layer in the scale convention used by the finite packet
estimates. Its target is the original physical time. -/
abbrev positivePacketParent {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1)) :
    ExactOuterLayer μ (outerFastScale z n) 1 :=
  ⟨parent.flow,parent.target,parent.parentGradient,parent.normal,parent.amplitudeDirection,
    parent.normalUnit,parent.amplitudeUnit,parent.perpendicular,parent.couplingRange,parent.tiltRange,
    parent.solves,parent.odd,parent.weighted,parent.initialRegularity⟩

theorem OuterParentOnNextWindow.positive_packet_window {μ z U R B C : ℝ} {n : ℕ}
    {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow parent U R B C Φ) :
    FirstChildOnNextPacketWindow (positivePacketParent parent) U R B C := by
  obtain ⟨K,hK,price,bound⟩ := window.distortion
  exact ⟨window.target_pos,window.advance,window.delay_lower,window.delay_upper,window.target_before_stop,
    window.stop_inside,window.solves,window.smooth,Φ,K,hK,price,window.initial,window.particles,
    window.forward,window.inverse,bound,window.scheduled,window.next_radius⟩

theorem OuterParentOnNextWindow.positive_profile_particles {μ z U R B C seedTime absolute : ℝ}
    {n : ℕ} {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow parent U R B C Φ) (hμ : 0 < μ)
    (curvature : SlowPacketHistoryCurvature μ (μ*U) seedTime absolute 1 parent.flow)
    (history : OuterPacketPositiveRayHistory parent seedTime absolute Φ) :
    FirstChildSecondRayParticleData (positivePacketParent parent) U R B C seedTime absolute 1 Φ := by
  obtain ⟨K,hK,price,bound⟩ := window.distortion
  exact ⟨K,hK,price,window.initial,window.particles,window.forward,window.inverse,bound,
    window.scheduled,window.next_radius,history.1,fun τ x => curvature.spatial_hessian_array_bound
      ⟨τ,τ.property.1,τ.property.2.trans (mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le)⟩ x,
    history.2⟩

/-- Use the action constant of the chosen history in the finite-profile
normalization. The change affects only its numerical upper bound. -/
def positivePacketProfileHessianCost (CH : ℝ) : ℝ :=
  (outerPacketVelocityGradientCost-(64*Real.exp 6+3)+Real.sqrt CH)^2

theorem positive_packet_profile_action_cost (CH : ℝ) :
    secondPacketHistoryActionConstant (positivePacketProfileHessianCost CH) = outerPacketHistoryActionCost CH := by
  have diff : 0 ≤ outerPacketVelocityGradientCost-(64*Real.exp 6+3)+Real.sqrt CH := by
    unfold outerPacketVelocityGradientCost
    linarith only [Real.exp_pos (6:ℝ),Real.sqrt_nonneg CH]
  unfold secondPacketHistoryActionConstant positivePacketProfileHessianCost outerPacketHistoryActionCost
  rw [Real.sqrt_sq diff]
  ring

theorem positive_packet_profile_label_cost (μ z C CH : ℝ) (n : ℕ) :
    secondPacketHistoryLabelCap μ (outerFastScale z n) C (positivePacketProfileHessianCost CH) =
      outerPacketHistoryLabelCost μ z C CH (n+1) := by
  unfold secondPacketHistoryLabelCap outerPacketHistoryLabelCost
  rw [positive_packet_profile_action_cost]
  rfl

theorem IsOuterPacketAmplitudeFamily.positive_profile_history {μ z CH : ℝ} {n : ℕ}
    {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space} {hL : 0 < μ*parent.target}
    {m₀ : Space} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space}
    (family : IsOuterPacketAmplitudeFamily parent Φ CH hL m₀ hn ξ u) :
    IsSecondPacketAmplitudeFamily (CH := positivePacketProfileHessianCost CH) (positivePacketParent parent)
      Φ (hL := hL) m₀ hn ξ u := by
  intro a
  refine ⟨(family.path a).1,?_,(family.path a).2⟩
  rintro rfl
  refine ⟨family.center_tangent,?_,family.center_upper⟩
  change -(8*(secondPacketHistoryActionConstant (positivePacketProfileHessianCost CH)+1)^2) ≤ _
  rw [positive_packet_profile_action_cost]
  exact family.center_lower

theorem IsOuterPacketForwardGeometry.positive_profile_geometry {μ z : ℝ} {n : ℕ}
    {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1))))}
    {F F₁ Z Z₁ : ℝ → ℝ} (geom : IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁) :
    IsSecondPacketPhysicalGeometry (positivePacketParent parent) Φ u D F F₁ Z Z₁ :=
  ⟨geom.center,geom.activation,geom.interval,geom.target,geom.stop,geom.cutoff,geom.height,geom.coupling,
    geom.angle,geom.epsilon,geom.target_scale,geom.horizon,geom.gradient,geom.ray,geom.amplitude,
    geom.error,geom.comparison⟩

end ChaplyginBlowup.Seed
