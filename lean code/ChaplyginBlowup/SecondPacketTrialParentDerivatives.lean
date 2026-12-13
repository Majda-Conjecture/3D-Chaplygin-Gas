import ChaplyginBlowup.SecondPacketLeadingRadialReserve
import ChaplyginBlowup.SecondPacketInverseCoefficientReadout
import ChaplyginBlowup.FirstPacketParentHessianBudget
import ChaplyginBlowup.ProfileTotalJetFirstDerivative

/-! The first physical derivatives used by the second Newton trial come
from the same closed coefficient representatives and material phase. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight EulerPacketMovingFrame

set_option maxRecDepth 16500 in
set_option maxHeartbeats 24000000 in
theorem exists_second_packet_trial_parent_derivative_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U Rold Bflow Cnext seedTime absolute budget ζ R : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      0 < μ → 1 ≤ R → 0 ≤ Cnext →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      let Λ := 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ w ∈ S, DifferentiableAt ℝ coeff.C w ∧ DifferentiableAt ℝ coeff.V w ∧
        ‖fderiv ℝ coeff.C w‖ ≤ Real.exp (C*Λ) ∧
        ‖fderivWithin ℝ φ S w‖ ≤ Real.exp (C*Λ) := by
  obtain ⟨D,hD,arrays⟩ := exists_second_packet_inverse_coefficient_readout 2
  let C := 3+(2:ℝ)^16*D+Real.log 4
  have hC : 0 < C := by unfold C; positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine ⟨C,hC,?_⟩
  intro μ z U Rold Bflow Cnext seedTime absolute budget ζ R activationTime child Φ Ψ hμ hR hNext
    window center T hT I S Y m₀ φ Λ same coeff w hw
  have hΛ : 1 ≤ Λ := by
    obtain ⟨K,hK,hB,_⟩ := center.1
    have hΓ : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) :=
      mul_nonneg hNext (Real.rpow_nonneg (by change 0 ≤ (z^2)^2; positivity) _)
    unfold Λ
    linarith only [(Real.log_nonneg hK).trans hB,hΓ]
  obtain ⟨H,r,A,L,hH,hr,hA,hL,paid,_,cJet,_,normalJet,_⟩ := arrays hμ hR window center same coeff
  let J := 1+(2:ℝ)^16*D+Real.log 4
  have hJet : H*weight 1 A r ≤ Real.exp (J*Λ) :=
    (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by decide : 1 ≤ 2)) (zero_le_one.trans hH)).trans
      (first_packet_parent_order_two_cost hH hr hL hΛ paid)
  have hWeight : 0 ≤ weight 1 A r := by
    have hr₀ := zero_le_one.trans hr
    unfold weight
    positivity
  have hCap : 2*(H*weight 1 A r) ≤ Real.exp (C*Λ) := calc
    _ ≤ Real.exp (2*Λ)*Real.exp (J*Λ) := mul_le_mul (by linarith only [Real.add_one_le_exp (2*Λ),hΛ])
      hJet (mul_nonneg (zero_le_one.trans hH) hWeight) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold C J; ring
  have near := (isOpen_Ioo.prod isOpen_univ).mem_nhds (coeff.closed_subset_collar hw)
  have sound := (coeff.sound_joint.contDiffAt near).differentiableAt (by norm_num)
  have velocity := (coeff.velocity_joint.contDiffAt near).differentiableAt (by norm_num)
  refine ⟨sound,velocity,?_,?_⟩
  · rw [← sound.fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) w hw)]
    exact (cJet.closed_first_derivative_le (by decide) hT coeff.sound_closed ⟨w.1,hw.1⟩ w.2).trans
      (by rw [← two_mul,mul_assoc]; exact hCap)
  · let m (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    obtain ⟨smooth,_,material,_,space⟩ := center.profile_particles.actual_material_phase hμ window
    have speed : ‖child.flow.v w.1 w.2‖ ≤ 1 := by
      have h := center.2.2.2.2.1 w hw
      linarith only [h.2.1,h.2.2]
    have normM : ‖m w‖ ≤ H*weight 1 A r := by
      have h := normalJet ⟨w.1,hw.1⟩ 0 (Nat.zero_le _) w.2 0
      simp only [norm_iteratedFDeriv_zero,profileSlabTimeSlice,iteratedDerivWithin_zero,
        profileTimeFactor,Nat.factorial_zero,Nat.cast_one,pow_zero,one_pow,mul_one,Nat.add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by decide : 0 ≤ 1)) (zero_le_one.trans hH))
    exact (transported_phase_derivative_norm_le (m := m) smooth (fun t x => (space t x).2.2.1)
      material hw speed).trans ((mul_le_mul_of_nonneg_left normM zero_le_two).trans hCap)

end ChaplyginBlowup.Seed
