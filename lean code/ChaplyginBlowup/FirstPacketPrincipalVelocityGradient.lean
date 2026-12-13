import ChaplyginBlowup.OuterSeedFirstPacketProfiles

/-! The fast spatial derivative at the true centered particle, with the
moving frame and shear height of the original ray at every closed time. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

def FirstOuterRayPhysicalFlow.principalVelocityGradient {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (freq : ℝ) (a : SpaceTime → Space)
    (z : SpaceTime) : Space →L[ℝ] Space :=
  let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
  let m := (velocityJacobian Y z).adjoint n₀
  let s := deriv (Angle.profile ℓ) (freq*innerSL ℝ n₀ (Y z))
  (innerSL ℝ m).smulRight (s • a z)

def FirstOuterRayPhysicalFlow.centerShearHeight {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (τ : ℝ) : ℝ :=
  let D := ray.data
  D.amplitude*(‖D.r D.center τ‖*‖D.w D.center τ‖)/ℓ

set_option maxHeartbeats 4500000 in
theorem FirstOuterPacketLeadingProfilesOn.center_shear_of_leading_profile
    {μ S ℓ K freq : ℝ} {v a : SpaceTime → Space} {c : SpaceTime → ℝ} {N : ℕ}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} {V : ℕ → SoundProfile}
    (leading : FirstOuterPacketLeadingProfilesOn ray c N a V) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    ray.centerShearHeight ray.data.targetTime = ray.data.hchild ∧
    ∀ t : Icc (0:ℝ) (S/μ),
      let r := ray.data.r ray.data.center (μ*t)
      let u := ray.data.w ray.data.center (μ*t)
      ray.principalVelocityGradient freq a (t,0) =
        (μ*ray.centerShearHeight (μ*t)) • (innerSL ℝ (unit r)).smulRight (unit u) := by
  constructor
  · change ray.data.amplitude*ray.data.targetSize/ℓ = ray.data.hchild
    rw [leading.2.1]
    field_simp [hℓ.ne']
  intro t r u
  let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
  let m := (velocityJacobian Y (t,0)).adjoint n₀
  have hx : ray.maps t ray.data.center = 0 := by rw [ray.center,ray.center_fixed t]
  have origin : Y (t,0) = 0 := by
    change (ray.maps t).symm 0 = 0
    conv_lhs => rw [← ray.center_fixed t]
    exact (ray.maps t).symm_apply_apply 0
  have material := (ray.closed_material_phase n₀).2.2.2.2.1 t ray.data.center
  have hm : m = r := by
    change (velocityJacobian Y (t,ray.maps t ray.data.center)).adjoint n₀ = _ at material
    rw [hx] at material
    exact material.trans (ray.phaseNormal t ray.data.center).symm
  have ha : a (t,0) = (μ*ray.data.amplitude) • u := by
    have actual := leading.2.2.2.1 t ray.data.center
    change a (t,ray.maps t ray.data.center) =
      (μ*ray.data.amplitude*SpatialCutoff.χ₀ (ℓ⁻¹ • (ray.data.center : Space))) • u at actual
    rwa [hx,ray.center,smul_zero,SpatialCutoff.cutoff_one (by simp),mul_one] at actual
  change (innerSL ℝ m).smulRight (deriv (Angle.profile ℓ) (freq*innerSL ℝ n₀ (Y (t,0))) • a (t,0)) =
    (μ*(ray.data.amplitude*(‖r‖*‖u‖)/ℓ)) • (innerSL ℝ (unit r)).smulRight (unit u)
  rw [origin,map_zero,mul_zero,Angle.profile_slope_zero hℓ hℓ₁,ha,hm]
  by_cases hr : r = 0
  · simp [hr,unit]
  by_cases hu : u = 0
  · simp [hu,unit]
  apply ContinuousLinearMap.ext
  intro e
  simp only [unit,smulRight_apply,smul_apply,innerSL_apply_apply,real_inner_smul_left,smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hr,norm_ne_zero_iff.mpr hu]

end ChaplyginBlowup.Seed
