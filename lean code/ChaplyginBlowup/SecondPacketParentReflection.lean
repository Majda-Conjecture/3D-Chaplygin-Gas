import ChaplyginBlowup.FirstChildSecondAmplitudeLabelBounds
import ChaplyginBlowup.SeedSecondProfileReflection
import ChaplyginBlowup.ClosedParticleFlowReflection

/-! The same first correction gives the parent reflection for the
second packet. It is propagated through its actual forward and inverse
particles and to the slow history coefficients. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 14000 in
set_option maxHeartbeats 14500000 in
theorem IsFirstPacketExactOuterChild.closed_second_packet_parent_parity
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean cost Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq Bflow Cnext : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean cost Pparent P₀
      Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext) :
    ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, ∀ x,
      child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x := by
  obtain ⟨_,_,_,_,_,_,_,_,prepared⟩ := cert
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_end,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    finite,_low,_graphs,_radial,_phase⟩ := prepared
  obtain ⟨_,exactField⟩ := finite
  obtain ⟨_slice,_base,_rep,_reflect,_finite,_price,_trial,_z,_u,_U,_ζ,_identity,_solves,_initial,
    _weighted,_regularity,parity,_⟩ := exactField
  intro t ht x
  exact parity ⟨t,ht.1,ht.2.trans window.2.2.2.2.2.1.le⟩ x

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem FirstChildSecondRayParticleData.closed_particle_reflection
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ)
    (parity : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, ∀ x,
      child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x) :
    let T := child.nextPacketStop
    let X := slowParticleMap μ Φ
    (∀ t ∈ Icc (0:ℝ) T, ∀ x, Φ t (-x) = -Φ t x ∧ (Φ t).symm (-x) = -(Φ t).symm x) ∧
    ∀ τ ∈ Icc 0 (μ*T), ∀ a,
      velocityJacobian X (τ,-a) = velocityJacobian X (τ,a) ∧
      slowParticleVelocityGradient μ child.flow Φ (τ,-a) = slowParticleVelocityGradient μ child.flow Φ (τ,a) ∧
      slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) (-a)) =
        slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a) ∧
      ∀ m₀ : Space, transportedPhaseCovector X m₀ (τ,-a) = transportedPhaseCovector X m₀ (τ,a) := by
  intro T X
  let Xphys (w : SpaceTime) := Φ w.1 w.2
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let v := Function.uncurry child.flow.v
  let J := 36*Real.exp ((3:ℝ)^16*(Cnext*(outerFastScale z 2)^(7/16:ℝ)))
  let J₀ : ℝ≥0 := ⟨J,by dsimp only [J]; positivity⟩
  obtain ⟨_,_,_,initial,regular,hX,_,_,_,classes,_,_,_⟩ := data
  have smooth := window.2.2.2.2.2.2.2.1
  have measured := (classes 1 le_rfl).low_spatial_derivatives
  have jets (t : Icc (0:ℝ) T) :=
    closed_physical_low_spatial_jets smooth t (fun m hm a => (measured t m hm a).1)
  have lip (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : LipschitzWith J₀ (fun x => v (t,x)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((jets ⟨t,ht⟩).1.differentiable (by simp))
    intro a
    apply NNReal.coe_le_coe.mp
    have bound := ((jets ⟨t,ht⟩).2.2 1 (by decide) a).1
    rw [norm_iteratedFDeriv_one] at bound
    exact bound
  have odd := closedParticleFlow_odd_of_velocity_odd v Xphys Y lip
    (fun t ht x => (parity t ht x).2) initial regular.path_rate
    (fun t _ x => ⟨(Φ t).apply_symm_apply x,(Φ t).symm_apply_apply x⟩)
  refine ⟨odd,?_⟩
  intro τ hτ a
  let t : Icc (0:ℝ) T := ⟨τ/μ,div_nonneg hτ.1 hμ.le,
    (div_le_iff₀ hμ).mpr (hτ.2.trans_eq (mul_comm μ T))⟩
  let p (y : Space) := (1-((child.flow.ρ t y)⁻¹)^2)/(2*μ^2)
  let c (y : Space) := (child.flow.ρ t y)⁻¹
  have hPhi : ContDiff ℝ ∞ (Φ t : Space → Space) := contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun a _ => ⟨t.property,mem_univ a⟩))
  have F : velocityJacobian X (τ,-a) = velocityJacobian X (τ,a) :=
    fderiv_even_of_odd (hPhi.differentiable (by simp)) (fun x => (odd t t.property x).1) a
  have he : Φ (τ/μ) (-a) = -Φ (τ/μ) a := (odd t t.property a).1
  have M : slowParticleVelocityGradient μ child.flow Φ (τ,-a) =
      slowParticleVelocityGradient μ child.flow Φ (τ,a) := by
    rw [slowParticleVelocityGradient_eq_scaled,slowParticleVelocityGradient_eq_scaled,he]
    exact congrArg (fun A : Space →L[ℝ] Space => μ⁻¹ • A)
      (fderiv_even_of_odd ((jets t).1.differentiable (by simp)) (fun x => (parity t t.property x).2) (Φ t a))
  have hp : ContDiff ℝ ∞ p := (contDiff_const.sub ((jets t).2.1.pow 2)).div_const _
  have ep : Function.Even p := fun x => by
    change (1-(c (-x))^2)/(2*μ^2) = (1-(c x)^2)/(2*μ^2)
    unfold c
    rw [(parity t t.property x).1]
  have og : Function.Odd (gradient p) := by
    intro x
    change (toDual ℝ Space).symm (fderiv ℝ p (-x)) = -((toDual ℝ Space).symm (fderiv ℝ p x))
    rw [fderiv_odd_of_even (hp.differentiable (by simp)) ep,map_neg]
  have hg : ContDiff ℝ ∞ (gradient p) :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp (hp.fderiv_right (by simp))
  have H : slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) (-a)) =
      slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a) := by
    rw [he]
    exact fderiv_even_of_odd (hg.differentiable (by simp)) og (Φ t a)
  refine ⟨F,M,H,?_⟩
  intro m₀
  rw [transportedPhaseCovector,transportedPhaseCovector,inverseFlowJacobian,inverseFlowJacobian,F]

end ChaplyginBlowup.Seed
