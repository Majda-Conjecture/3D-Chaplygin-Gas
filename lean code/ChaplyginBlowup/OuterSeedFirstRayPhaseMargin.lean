import ChaplyginBlowup.OuterSeedFirstRayAmplitude

/-! The same inverse particle map gives a uniform nonvanishing bound
for the physical phase normal on the first packet slab. -/

noncomputable section

open Set ContinuousLinearMap

namespace ChaplyginBlowup.Seed

open Acoustic Ray

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 9500000 in
/-- Read the phase margin from the distortion of the actual parent flow.
The upper bound uses the inverse Jacobian and the lower bound uses the
pullback by its forward Jacobian. -/
theorem FirstOuterRayPhysicalFlow.closed_phase_normal_bounds
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hK : 0 < K) :
    let I := Icc (0:ℝ) (S/μ)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    ∀ (t : I) x, K⁻¹ ≤ ‖m (t,x)‖ ∧ ‖m (t,x)‖ ≤ K := by
  intro I Y m t x
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let y := Y (t,x)
  let F := velocityJacobian X (t,y)
  let A := inverseFlowJacobian X (t,y)
  have hxy : X (t,y) = x := (ray.maps t).apply_symm_apply x
  obtain ⟨_,_,_,_,hOnFlow,_,_⟩ := ray.closed_material_phase n₀
  have hTransport : m (t,x) = transportedPhaseCovector X n₀ (t,y) :=
    (congrArg (fun z => m (t,z)) hxy).symm.trans (hOnFlow t y)
  have hn₀ : ‖n₀‖ = 1 := by
    rw [first_outer_phase_normal_eq_axis_two]
    simp [axis,PiLp.norm_single]
  have hPullback : F.adjoint (m (t,x)) = n₀ := by
    rw [hTransport]
    exact transportedPhaseCovector_pullback (ray.regular.jacobian_isUnit t y) n₀
  obtain ⟨hF,hA⟩ := ray.distortion t y
  constructor
  · rw [← one_div]
    apply (div_le_iff₀ hK).mpr
    rw [← hn₀,← hPullback]
    calc
      ‖F.adjoint (m (t,x))‖ ≤ ‖F‖*‖m (t,x)‖ := by
        simpa only [adjoint.norm_map] using F.adjoint.le_opNorm (m (t,x))
      _ ≤ ‖m (t,x)‖*K := (mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [hTransport]
    change ‖A.adjoint n₀‖ ≤ K
    calc
      _ ≤ ‖A‖*‖n₀‖ := by simpa only [adjoint.norm_map] using A.adjoint.le_opNorm n₀
      _ ≤ K := by rw [hn₀,mul_one]; exact hA

/-- This is the squared range used by the reciprocal phase projection
and by the acoustic symbol on the actual first packet. -/
theorem FirstOuterRayPhysicalFlow.closed_phase_normal_sq_range
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hK : 0 < K) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    ∀ z ∈ Ω, ‖m z‖^2 ∈ Icc (K^2)⁻¹ (K^2) := by
  intro Ω Y m z hz
  obtain ⟨hl,hu⟩ := ray.closed_phase_normal_bounds hK ⟨z.1,hz.1⟩ z.2
  exact ⟨(inv_pow K 2).symm.le.trans (pow_le_pow_left₀ (inv_nonneg.mpr hK.le) hl 2),
    pow_le_pow_left₀ (norm_nonneg _) hu 2⟩

end ChaplyginBlowup.Seed
