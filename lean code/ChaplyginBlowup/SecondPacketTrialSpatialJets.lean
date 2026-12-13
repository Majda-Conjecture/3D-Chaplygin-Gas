import ChaplyginBlowup.SecondPacketInverseCoefficientReadout
import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.FirstPacketLowSpatialInputs
import ChaplyginBlowup.FirstPacketParentHessianBudget
import ChaplyginBlowup.FirstPacketSecondSoundCoefficientJets
import ChaplyginBlowup.FirstPacketHessianArrayCost

/-! Read the second Newton trial's scalar and phase spatial jets from
the exact parent and the measured coefficient of the same finite sum. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight

set_option maxRecDepth 14500 in
set_option maxHeartbeats 24000000 in
theorem exists_second_packet_trial_spatial_jet_cost (N : ℕ) (hN : 2 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ z U Rold Bflow Cnext seedTime absolute budget ζ R Ucost Ugrad Peak : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      0 < μ → 1 ≤ R → 0 ≤ Cnext →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let ℓ := Real.exp (-8*z^2)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      let Λ := 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {K : Set Space} {amp : I → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) R N N X normal K old φ amp leading)
        (amplitude : SpaceTime → Space),
      let sound₂ (w : SpaceTime) :=
        2*⟪normal w,velocityJacobian coeff.V w (amplitude w)⟫_ℝ/(coeff.C w*‖normal w‖^2)
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        sound₂ (t,x)*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) →
      1 ≤ Ucost → Ugrad ≤ Ucost → P.CommonCostBound Ucost Ugrad → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      let B := Real.exp (C*Ucost)
      let E := Real.exp (C*Λ)
      (∀ (t : I) x, |sound₂ (t,x)| ≤ B ∧ ‖gradient (fun y => sound₂ (t,y)) x‖ ≤ B ∧
        ‖fderiv ℝ (gradient (fun y => sound₂ (t,y))) x‖ ≤ B) ∧
      (∀ (t : I) x, |coeff.C (t,x)| ≤ E ∧ ‖gradient (fun y => coeff.C (t,y)) x‖ ≤ E ∧
        ‖fderiv ℝ (gradient (fun y => coeff.C (t,y))) x‖ ≤ E) ∧
      ∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ E^i := by
  let L := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖
  let Carray := (2+Real.log (2:ℝ)+Real.log (4:ℝ)+Real.log (max 1 (N:ℝ))+Real.log (2:ℝ))+
    (5+(4:ℝ)^16+2*Real.log (24:ℝ))+Real.log (256:ℝ)+Real.log (max 1 L)
  obtain ⟨C,hC,coefficients⟩ := exists_second_packet_inverse_coefficient_readout 2
  let Csp := 1+(2:ℝ)^16*C+Real.log 4
  let Ctotal := max Carray Csp
  have hCsp : 1 ≤ Csp := by
    unfold Csp
    linarith only [mul_nonneg (by norm_num : 0 ≤ (2:ℝ)^16) hC.le,
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine ⟨Ctotal,hCsp.trans (le_max_right _ _),?_⟩
  intro μ z U Rold Bflow Cnext seedTime absolute budget ζ R Ucost Ugrad Peak activationTime child Φ Ψ hμ hR hNext
    window center T hT I ℓ X Y m₀ normal φ Λ same coeff old K amp leading P amplitude sound₂ second
    hU hAU common peakPrice active B E
  have hPeak : 0 ≤ Peak := (active ⟨0,le_rfl,hT.le⟩).1.le.trans (active _).2
  have hA : P.A ≤ Ucost := (le_add_of_nonneg_left zero_le_one).trans (common.1.trans hAU)
  have arr := firstPacket_hessian_caps_of_measured_arrays (L := L) P.meanCap P.oscillationCap hN hU
    (norm_nonneg _) P.exponent_nonneg hA P.radius_one_le common.2.1 hPeak peakPrice P.caps_nonneg common.2.2
  have bPrice := arr.2.1.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left Carray Csp) (zero_le_one.trans hU)))
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have readSecond := P.second_sound_coefficient_spatial_jets hT hN hℓ hℓ₁ hPeak active sound₂ second
  refine ⟨fun t x => ⟨((readSecond t).2 x).1.trans bPrice,((readSecond t).2 x).2.1.trans bPrice,
    ((readSecond t).2 x).2.2.trans bPrice⟩,?_⟩
  have Λ₁ : 1 ≤ Λ := by
    obtain ⟨K,hK,logK,_⟩ := center.1
    have Γ₀ : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) :=
      mul_nonneg hNext (Real.rpow_nonneg (by change 0 ≤ (z^2)^2; positivity) _)
    unfold Λ
    linarith only [(Real.log_nonneg hK).trans logK,Γ₀]
  obtain ⟨H,r,A,Q,hH,hr,ha,hQ,cost,_,soundJets,_,normalJets,_⟩ :=
    coefficients hμ hR window center same coeff
  have soundPrice : H*weight 2 A r ≤ E := (first_packet_parent_order_two_cost hH hr hQ Λ₁ cost).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right Carray Csp) (zero_le_one.trans Λ₁)))
  have E₁ : 1 ≤ E := Real.one_le_exp (mul_nonneg (zero_le_one.trans (hCsp.trans (le_max_right _ _)))
    (zero_le_one.trans Λ₁))
  have phasePrice : max 1 (H*weight 1 A r) ≤ E := max_le E₁
    ((mul_le_mul_of_nonneg_left (weight_mono_order ha hr (by decide : 1 ≤ 2)) (zero_le_one.trans hH)).trans soundPrice)
  obtain ⟨smoothφ,smoothNormal,_,_,phase⟩ := center.profile_particles.actual_material_phase hμ window
  obtain ⟨graph,sound⟩ := closed_parent_hessian_spatial_inputs hT ha hr (zero_le_one.trans hH)
    (mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hQ) _))
    soundJets normalJets coeff.sound_closed smoothφ smoothNormal (fun t x => (phase t x).2.2.1)
  refine ⟨fun t x => ⟨(sound t x).1.trans soundPrice,(sound t x).2.1.trans soundPrice,
    (sound t x).2.2.trans soundPrice⟩,?_⟩
  intro t x i hi hj
  refine (graph t x i hi hj).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ?_ i)
  simpa only [profileTimeFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using phasePrice

end ChaplyginBlowup.Seed
