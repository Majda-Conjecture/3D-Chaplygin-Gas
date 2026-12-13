import ChaplyginBlowup.FirstPacketPhysicalLeadingHessian
import ChaplyginBlowup.FirstRayParentGradientAtTarget
import ChaplyginBlowup.OuterScaleWidths

/-! The physical first ray fixes the scale of its parent gradient on
the packet support. Its target clock controls a/ε, and the transported
primary shear is estimated on the full normalized horizon. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 8000000 in
theorem FirstOuterRayPhysicalFlow.velocity_jacobian_on_first_packet_labels
    {μ S ℓ K X : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hX : 0 < X) (target : ray.data.targetTime = outerSlowWidth (X^(1/4:ℝ)) 0)
    (width : ray.data.Θ ≤ 4*X^2) (t : Icc (0:ℝ) (S/μ)) (ξ : Metric.closedBall (0:Space) ℓ) :
    ‖velocityJacobian v (t,ray.maps t ξ)‖ ≤ 96*(μ*X^1000) := by
  have hx : (X^(1/4:ℝ))^(4:ℕ) = X := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hX.le]
    norm_num
  have clock : ray.data.targetTime = (X^498)⁻¹ := by
    change ray.data.targetTime = (((X^(1/4:ℝ))^4)^498)⁻¹ at target
    rwa [hx] at target
  have slow : μ*(t:ℝ) ∈ Icc ray.data.t₀ (ray.data.time ray.data.H) := by
    rw [ray.start,ray.horizon]
    exact ⟨mul_nonneg hμ.le t.property.1,(mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans_eq
      (by field_simp)⟩
  let τ := scaledTime ray.data.t₀ ray.data.a ray.data.ε (μ*t)
  have hτ : τ ∈ Icc 0 ray.data.H := scaledTime_mem ray.data.a_pos ray.data.epsilon_pos slow
  have actualTime : ray.data.time τ = μ*t := physicalTime_scaledTime ray.data.a_pos.ne' ray.data.epsilon_pos.ne'
  have matrix := Ray.physicalGeometry_first_parent_gradient_le_on_horizon ray.data hX width ray.start clock ξ hτ
  rw [actualTime] at matrix
  rw [ray.gradient,norm_smul,Real.norm_of_nonneg hμ.le]
  exact (mul_le_mul_of_nonneg_left matrix hμ.le).trans_eq (by ring)

set_option maxHeartbeats 6500000 in
theorem FirstOuterPacketLeadingProfilesOn.first_packet_leading_hessian_absolute_at_seed_scale
    {μ S ℓ K X : ℝ} {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (hμ : 0 < μ) (hX : 0 < X) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (target : ray.data.targetTime = outerSlowWidth (X^(1/4:ℝ)) 0) (width : ray.data.Θ ≤ 4*X^2) :
    let D := ray.data
    let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
    let m (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
    let A := 64*Real.exp 6
    let d := 8232*Real.exp 9*D.Θ^5*Real.exp (-(1/(4*D.σ)))
    d ≤ 1 → ∀ (t : Icc (0:ℝ) (S/μ)) (x : Space) (β : ℝ),
      let J := velocityJacobian v (t,x)
      let H := leadingPacketEnthalpyHessian (m (t,x)) 1
        (⟪m (t,x),J (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) β)
      ‖H‖ ≤ 2*(96*(μ*X^1000))*((A+1)*μ*D.hchild) := by
  intro D Y m A d early t x
  obtain ⟨y,rfl⟩ := (ray.maps t).surjective x
  intro β J H
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have cost : 0 ≤ (A+1)*μ*D.hchild := by positivity [D.child_nonneg]
  by_cases hy : y ∈ Metric.closedBall (0:Space) ℓ
  case neg =>
    have ha := profiles.amplitude_zero_outside hℓ hℓ₁ t y
      (fun inside => hy (Metric.closedBall_subset_closedBall (by linarith only [hℓ]) inside))
    have zeroH : H = 0 := by simp [H,ha,leadingPacketEnthalpyHessian]
    rw [zeroH,norm_zero]
    exact mul_nonneg (by positivity) cost
  let ξ : Metric.closedBall (0:Space) ℓ := ⟨y,hy⟩
  have cap := ray.velocity_jacobian_on_first_packet_labels hμ hX target width t ξ
  have actual := profiles.physical_leading_enthalpy_hessian_bounds hμ hℓ hℓ₁ early t (ray.maps t y) β
  exact actual.2.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cap zero_le_two) cost)

end ChaplyginBlowup.Seed
