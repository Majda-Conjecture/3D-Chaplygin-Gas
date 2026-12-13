import ChaplyginBlowup.FirstPacketRaySignedBounds
import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.PacketLeadingHessianNorm

/-! The explicit fast enthalpy matrix in the first finite expansion on
the closed physical slab. The ray readout uses the parent velocity and
the derivative of its inverse particle map at the same Eulerian point. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 6500000 in
theorem FirstOuterPacketLeadingProfilesOn.physical_leading_enthalpy_hessian_bounds
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    let D := ray.data
    let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
    let m (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
    let A := 64*Real.exp 6
    let d := 8232*Real.exp 9*D.Θ^5*Real.exp (-(1/(4*D.σ)))
    d ≤ 1 → ∀ (t : Icc (0:ℝ) (S/μ)) (x : Space) (β : ℝ),
      let s := deriv (Angle.profile ℓ) β
      let J := velocityJacobian v (t,x)
      let H := leadingPacketEnthalpyHessian (m (t,x)) 1 (⟪m (t,x),J (a (t,x))⟫_ℝ*s)
      |s| *‖a (t,x)‖*‖m (t,x)‖ ≤ (A+1)*μ*D.hchild ∧
        ‖H‖ ≤ 2*‖J‖*((A+1)*μ*D.hchild) ∧
        ∀ q : Space, ⟪H q,q⟫_ℝ ≤ (2*μ*D.hchild*‖J‖*(ℓ*A+d))*‖q‖^2 := by
  intro D Y m A d early t x
  obtain ⟨y,rfl⟩ := (ray.maps t).surjective x
  intro β s J H
  suffices bounds : |s| *‖a (t,ray.maps t y)‖*‖m (t,ray.maps t y)‖ ≤ (A+1)*μ*D.hchild ∧
      ∀ q : Space, ⟪H q,q⟫_ℝ ≤ (2*μ*D.hchild*‖J‖*(ℓ*A+d))*‖q‖^2 by
    exact ⟨bounds.1,(leadingPacketEnthalpyHessian_norm_le _ _ J s).trans
      (mul_le_mul_of_nonneg_left bounds.1 (mul_nonneg zero_le_two (norm_nonneg J))),bounds.2⟩
  by_cases hy : y ∈ Metric.closedBall (0:Space) ℓ
  case neg =>
    have ha := profiles.amplitude_zero_outside hℓ hℓ₁ t y
      (fun inside => hy (Metric.closedBall_subset_closedBall (by linarith only [hℓ]) inside))
    have zeroH : H = 0 := by simp [H,ha,leadingPacketEnthalpyHessian]
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hd : 0 ≤ d := by dsimp only [d]; positivity [D.Theta_pos]
    simp only [ha,norm_zero,mul_zero,zero_mul,zeroH,zero_apply,inner_zero_left]
    exact ⟨by positivity [D.child_nonneg],fun q => by positivity [D.child_nonneg]⟩
  let ξ : Metric.closedBall (0:Space) ℓ := ⟨y,hy⟩
  let M := D.M ξ (μ*t)
  let u := D.w ξ (μ*t)
  let r := D.r ξ (μ*t)
  let α := μ*D.amplitude*SpatialCutoff.χ₀ (ℓ⁻¹ • y)
  have hm : m (t,ray.maps t y) = r :=
    ((ray.closed_material_phase n₀).2.2.2.2.1 t y).trans (ray.phaseNormal t ξ).symm
  have ha : a (t,ray.maps t y) = α • u := profiles.2.2.2.1 t ξ
  have hJ : J = μ • M := ray.gradient t ξ
  have hn₀ : n₀ ≠ 0 := by
    rw [first_outer_phase_normal_eq_axis_two]
    exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single])
  have hr : r ≠ 0 := hm ▸ (ray.closed_material_phase n₀).2.2.2.2.2.2 hn₀ (t,ray.maps t y) ⟨t.property,mem_univ _⟩
  have ht : μ*(t:ℝ) ∈ Icc D.t₀ (D.time D.H) := by
    rw [ray.start,ray.horizon]
    exact ⟨mul_nonneg hμ.le t.property.1,(mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans_eq
      (by field_simp)⟩
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := ray.geometry
  have actual := physicalGeometry_first_packet_signed_bounds geometry ξ ht hμ.le hℓ hℓ₁
    ray.amplitude_radius (SpatialCutoff.cutoff_range (ℓ⁻¹ • y)) (le_refl ‖M‖) hr β early
  have split : H = leadingPacketEnthalpyHessian r α ((μ*⟪r,M u⟫_ℝ)*s) := by
    dsimp only [H]
    rw [hm,ha,hJ]
    simp only [smul_apply,map_smul,real_inner_smul_right]
    unfold leadingPacketEnthalpyHessian
    congr 1
    ring
  have normJ : ‖J‖ = μ*‖M‖ := by rw [hJ,norm_smul,Real.norm_of_nonneg hμ.le]
  refine ⟨by simpa only [hm,ha] using actual.1,?_⟩
  intro q
  rw [split,normJ]
  exact (actual.2 q).trans_eq (by ring)

end ChaplyginBlowup.Seed
