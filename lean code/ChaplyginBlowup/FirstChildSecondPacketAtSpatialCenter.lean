import ChaplyginBlowup.FirstChildActivationRemainder
import ChaplyginBlowup.ExactOuterLayerFixedCenter
import ChaplyginBlowup.SelectedFirstChildSecondPacketRayHistory

/-! The previous exact child, its Eulerian origin, and the positive
history of the next packet on that same physical solution. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Ray

def FirstChildSecondCenterData {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (U R Bflow Cnext seedTime absolute budget ζ : ℝ) (Φ : ℝ → Space ≃ₜ Space)
    (activationTime : PacketActivationTime z := ⟨outerSlowWidth z 0,le_rfl⟩) : Prop :=
  FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ ∧
  FirstChildCenterActivationBudget child ζ activationTime ∧
  (∀ t ∈ Icc (0:ℝ) child.nextPacketStop, Φ t 0 = 0 ∧ (Φ t).symm 0 = 0) ∧
  (∀ τ ∈ Icc (0:ℝ) (μ*child.nextPacketStop), slowParticleVelocityGradient μ child.flow Φ (τ,0) =
    μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0) ∧
  (∀ w ∈ Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space),
    let c := (child.flow.ρ w.1 w.2)⁻¹
    (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
      ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c) ∧
  NextPacketFiniteStateMargins child

/-- Data used by the leading profile on a positive activation window.
The origin and the ray use the same initialized particle family. -/
structure CenteredPacketProfileParticles {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (U R Bflow Cnext seedTime absolute budget : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop where
  ray : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ
  origin : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, Φ t 0 = 0 ∧ (Φ t).symm 0 = 0

theorem FirstChildSecondCenterData.profile_particles {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime) :
    CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ :=
  ⟨center.1,center.2.2.1⟩

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14500 in
set_option maxHeartbeats 25000000 in
theorem IsFirstPacketExactOuterChild.second_packet_at_spatial_center
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    {Bflow Cnext seedTime absPhys budgetPhys absolute budget ζ : ℝ}
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext)
    (physical : ExactPhysicalPacketCurvature (S/μ) absPhys budgetPhys child.flow)
    (curvature : SlowPacketHistoryCurvature μ S seedTime absolute budget child.flow)
    (target : ray.data.targetTime = outerSlowWidth z 0)
    (horizon : S = ray.data.targetTime+6*outerSlowWidth z 1)
    (seedClock : S ≤ seedTime) (small : budget ≤ 1) (hf₂ : 2 ≤ freq)
    (scales : FirstChildActivationScales z ζ) :
    ∃ Φ : ℝ → Space ≃ₜ Space, FirstChildSecondCenterData child (S/μ) R Bflow Cnext
      seedTime absolute budget ζ Φ := by
  obtain ⟨Φ,D,hD,logD,start,regular,smoothX,smoothY,jac,jets,classes,action⟩ :=
    window.particle_history physical curvature hμ seedClock small
  have inside : child.nextPacketStop < S/μ := window.2.2.2.2.2.1
  have nominal : child.target+6*outerSlowWidth z 1/μ = S/μ := by rw [cert.1,← add_div,← horizon]
  have center := child.closed_particles_fix_origin (window.1.trans (window.2.1.trans window.2.2.2.2.1))
    (inside.trans_eq nominal.symm) (start 0) regular smoothY
  have stop : μ*child.nextPacketStop ≤ S := by rw [mul_comm]; exact (le_div_iff₀ hμ).mp inside.le
  refine ⟨Φ,⟨D,hD,logD,start,regular,smoothX,smoothY,jac,jets,classes,action,?_,
    window.activation_ray_history physical regular start hμ action⟩,cert.activation_remainder target scales,center,?_,
    cert.parent_state_margin hf₂ inside.le,cert.next_finite_prefix_state hf₂ scales.1 window⟩
  · intro τ x
    exact curvature.spatial_hessian_array_bound ⟨τ,τ.property.1,τ.property.2.trans stop⟩ x
  · intro τ hτ
    have htime : τ/μ ∈ Icc (0:ℝ) child.nextPacketStop :=
      ⟨div_nonneg hτ.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using hτ.2)⟩
    have scaled := slowParticleVelocityGradient_eq_scaled μ child.flow Φ τ (0:Space)
    change slowParticleVelocityGradient μ child.flow Φ (τ,0) = μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) (Φ (τ/μ) 0) at scaled
    rwa [(center _ htime).1] at scaled

end ChaplyginBlowup.Seed
