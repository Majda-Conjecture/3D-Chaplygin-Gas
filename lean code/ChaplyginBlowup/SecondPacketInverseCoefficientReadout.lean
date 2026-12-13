import ChaplyginBlowup.SecondPacketCommonCoefficientWeights
import ChaplyginBlowup.SecondPacketClosedInverseFlow
import ChaplyginBlowup.ClosedParentLagrangianCoefficientAgreement
import ChaplyginBlowup.ProfileTotalJetSpatialWords
import ChaplyginBlowup.SoundProfileStageInputWidening

/-! Read the actual packet's arrays in the mean-inverse representatives.
The same radius and order weight are used on both time faces. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 14500 in
set_option maxHeartbeats 21000000 in
theorem exists_second_packet_inverse_coefficient_readout (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
    0 < μ → 1 ≤ R' →
    ∀ (window : FirstChildOnNextPacketWindow child U R Bflow Cnext),
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    EqOn Ψ Φ I →
    ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
    let X (w : SpaceTime) := Ψ w.1 w.2
    let Y (w : SpaceTime) := (Ψ w.1).symm w.2
    let Y₀ (w : SpaceTime) := (Φ w.1).symm w.2
    let Z (w : SpaceTime) := energyPairMap (coeff.C w,coeff.V w)
    let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let b (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint m₀
    let inv (w : SpaceTime) := (⟪b w,b w⟫_ℝ)⁻¹
    ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
      Real.log H+Real.log r+A+Real.log L ≤ C*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ∧
      let grade (j : ℕ) := H*profileTimeFactor L j
      ProfileTotalJetBound T coeff.V N 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T coeff.C (N+1) 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T (soundFibreEquiv ∘ old) (N+1) 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T b (N+1) 0 A r grade ∧
      ProfileTotalJetBound T inv (N+1) 0 A r grade ∧
      ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r grade ∧
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r grade ∧
      ProfileTotalJetBound T (coeff.V ∘ flowLift X) (N+1) 0 A r grade ∧
      ProfileTotalJetBound T (coeff.C ∘ flowLift X) (N+1) 0 A r grade ∧
      (∀ (t : I) j, j ≤ N+1 → ∀ x m,
        ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) ∧
      (∀ (t : I) j, j ≤ N+1 → ∀ x m,
        ‖orderedWordJet transverseLabelAngleAxis
          (profileSlabTimeSlice T (profilePhaseDirection b) j t) x m‖ ≤ grade j*weight (m+j) A r) ∧
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ H ∧ ‖Y (t,x)-x‖ ≤ H) ∧
      ∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
        ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r := by
  obtain ⟨C,hC,arrays⟩ := exists_second_packet_common_coefficient_weights N
  refine ⟨C+Real.log 2,hC.trans_le (le_add_of_nonneg_right (Real.log_nonneg one_le_two)),?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ Ψ hμ hR window center
    T hT I same coeff X Y Y₀ Z old m₀ b inv
  obtain ⟨H,r,A,L,hH,hr,hA,hL,paid,hv,hc,hOld,hb,hi,hDX,hDY,hVX,hCX,phaseWords,move,spatial⟩ :=
    arrays hμ hR window center
  let S := I ×ˢ (univ : Set Space)
  let c (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
  let v := Function.uncurry child.flow.v
  obtain ⟨Xeq,Yeq,sameDx,_sameDy,sameLiftDy,sameLiftV,sameLiftC⟩ :=
    physicalFlow_coefficients_eqOn_of_closed_homeomorphisms same coeff.velocity_agree coeff.sound_eq
  have sameOld : EqOn (soundFibreEquiv ∘ old) (soundFibreEquiv ∘ (fun w => (v w,c w))) S := by
    intro w hw
    simp only [Function.comp_apply,old,coeff.sound_eq hw,coeff.velocity_agree hw,c,v]
  have hState := hOld.congr_closed sameOld
  have G : 1 ≤ 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ) := by
    obtain ⟨K,hK,hlog,_,_,_,_,_,_,classes,_⟩ := center.1
    obtain ⟨D,d,a,hD,hd,ha,hclass,_,_⟩ := classes R' hR
    have hFlow := (Real.log_nonneg hK).trans hlog
    have hClass := (add_nonneg (add_nonneg (Real.log_nonneg hD) (Real.log_nonneg hd)) ha).trans hclass
    linarith only [hFlow,hClass]
  have hr₂ : r ≤ 2*r := by linarith only [hr]
  have mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : SpaceTime → F} {q : ℕ} {B : ℕ → ℝ} (bnd : ProfileTotalJetBound T f q 0 A r B)
      (pos : ∀ j, 0 ≤ B j) : ProfileTotalJetBound T f q 0 A (2*r) B :=
    bnd.mono_radius (zero_le_one.trans hr) hr₂ fun j _ => pos j
  have hGrade (j : ℕ) := mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  have hConst (_ : ℕ) := zero_le_one.trans hH
  refine ⟨H,2*r,A,L,hH,hr.trans hr₂,hA,hL,?_,
    mono (hv.congr_closed coeff.velocity_agree) hConst,mono (hc.congr_closed coeff.sound_eq) hConst,
    mono hState hConst,mono hb hGrade,mono hi hGrade,mono (hDX.congr_closed sameDx) hGrade,
    mono (hDY.congr_closed sameLiftDy) hGrade,mono (hVX.congr_closed sameLiftV) hGrade,
    mono (hCX.congr_closed sameLiftC) hGrade,?_,
    fun t j hj x m => phaseWords t j hj m x,?_,?_⟩
  · rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hr).ne']
    nlinarith only [paid,mul_le_mul_of_nonneg_left G (Real.log_nonneg one_le_two)]
  · intro t j hj x m
    have h := hState.spatialWords hT (zero_le_one.trans hr) hConst
      (soundFibreEquiv.contDiff.comp_contDiffOn (coeff.velocity_closed.prodMk coeff.sound_closed)) t j hj x m
    simpa only [Nat.add_zero,Z,old,Function.comp_def,soundFibreEquiv_apply] using h
  · intro t x
    change ‖Ψ t x-x‖ ≤ H ∧ ‖(Ψ t).symm x-x‖ ≤ H
    rw [same t.property]
    exact move t x
  · intro n hn t x
    rw [eq_spatial_slice_of_eqOn Xeq t.property,eq_spatial_slice_of_eqOn Yeq t.property]
    have grow := mul_le_mul_of_nonneg_left
      (weight_le_of_parameters (le_refl A) (zero_le_one.trans hr) hr₂ n) (zero_le_one.trans hH)
    exact ⟨(spatial n hn t x).1.trans grow,(spatial n hn t x).2.trans grow⟩

end ChaplyginBlowup.Seed
