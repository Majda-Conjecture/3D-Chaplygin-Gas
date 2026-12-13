import ChaplyginBlowup.SecondNewtonFiniteTrialOnFirstParent
import ChaplyginBlowup.OuterCentralShear

/-! The physical geometry actually used for the second packet measures
the curl of the first exact solution at its own target. -/

noncomputable section
open Set InnerProductSpace ContinuousLinearMap
open EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem initial_geometry_error {α : Type*} (D : PhysicalGeometryData α) :
    8*(D.G+D.d) ≤ D.a/D.ε^2 := by
  have non : 0 ≤ D.G+D.d := add_nonneg (zero_le_one.trans D.G_lower) D.d_nonneg
  apply (le_div_iff₀ (sq_pos_of_pos D.epsilon_pos)).mpr
  calc
    8*(D.G+D.d)*D.ε^2 = (8*(D.G+D.d)*D.ε)*D.ε := by ring
    _ ≤ (8*(D.G+D.d))*D.ε := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) D.epsilon_le_one) D.epsilon_pos.le
    _ ≤ (60*(D.G+D.d)*D.target)*D.ε := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 60) non).trans
        (le_mul_of_one_le_right (by positivity) D.target_one)) D.epsilon_pos.le
    _ ≤ D.a := D.compression_guard.le

set_option maxRecDepth 11000 in
set_option maxHeartbeats 9000000 in
/-- At activation the second ray reads the physical gradient of the first
exact solution. Its leading shear is precisely the first manuscript
amplitude, and its background and error have already been paid for. -/
theorem SecondNewtonFiniteTrialOnFirstParent.first_curl_at_activation
    {μ z R cost : ℝ} {first : ExactOuterLayer μ z 1} {N : ℕ} {trial : SpaceTime → SoundState}
    {words : Option (ℕ × ℝ)} (packet : SecondNewtonFiniteTrialOnFirstParent first N R cost trial words)
    (hμ : 0 < μ) :
    μ*outerShearSize z 1/2 ≤ ‖curl (first.flow.v first.target) 0‖ := by
  obtain ⟨Φ,_,_,particles,_,hL,_,_,_,D,_,_,_,_,_,geometry,_⟩ := packet
  obtain ⟨center,active,interval,_,_,_,_,coupling,_,epsilon,_,_,matrix,_⟩ := geometry
  have start : D.t₀ ∈ D.S := by
    simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using
      D.time_mem (show (0:ℝ) ∈ Icc 0 D.H from ⟨le_rfl,D.horizon_pos.le⟩)
  have time : first.target ∈ Icc 0 first.nextPacketStop := by
    have lower : 0 < first.target := pos_of_mul_pos_right hL hμ.le
    have loc := start
    rw [interval,active] at loc
    exact ⟨lower.le,(mul_le_mul_iff_right₀ hμ).mp loc.2⟩
  let A := outerShearSize z 1
  have hA : 0 < A := Real.exp_pos z
  have a : 0 < first.coupling := coupling ▸ D.a_pos
  have strength : D.a/D.ε^2 = A := by
    rw [coupling,epsilon,Real.sq_sqrt (div_nonneg a.le hA.le)]
    change first.coupling/(first.coupling/A) = A
    field_simp
  have shear : primaryShear D.c D.m D.v D.t₀ = A := by
    simpa only [rescaledShear,physicalTime,mul_zero,add_zero,strength] using D.initial_shear
  have read : D.M D.center D.t₀ = μ⁻¹ • fderiv ℝ (first.flow.v first.target) 0 := by
    simp only [matrix,slowParticleVelocityGradient_eq_scaled,active,center,mul_div_cancel_left₀ _ hμ.ne',particles.origin _ time]
    rfl
  have measure := D.parent_decomposition D.center D.t₀ start
  rw [read,shear] at measure
  have physical := congrArg (fun M : Space →L[ℝ] Space => μ • M) measure
  simp only [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul] at physical
  have curlSize := outer_curl_lowerBound_of_rankOne hμ.le hA.le (unit (D.m D.t₀)) (unit (D.v D.t₀))
    (unit_norm (D.old_ray_nonzero _ start)) (unit_norm (D.old_velocity_nonzero _ start))
    (unit_inner_zero (D.old_tangent _ start)) (D.B D.t₀) (D.E D.center D.t₀) physical
  have error := (mul_le_mul_of_nonneg_left (add_le_add (D.B_bound _ start) (D.E_bound D.center _ start))
    (by norm_num : (0:ℝ) ≤ 8)).trans ((initial_geometry_error D).trans_eq strength)
  have left : A/2 ≤ A-4*‖D.B D.t₀‖-4*‖D.E D.center D.t₀‖ := by linarith only [error]
  exact (by linarith only [mul_le_mul_of_nonneg_left left hμ.le,curlSize] :
    μ*A/2 ≤ ‖curl (first.flow.v first.target) 0‖)

end ChaplyginBlowup.Seed
