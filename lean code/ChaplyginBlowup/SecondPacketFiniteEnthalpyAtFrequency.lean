import ChaplyginBlowup.FirstPacketFiniteSoundAndEnthalpyHessian
import ChaplyginBlowup.FirstPacketLowSpatialInputs
import ChaplyginBlowup.FirstPacketParentHessianBudget
import ChaplyginBlowup.SecondPacketInverseCoefficientReadout
import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.SecondPacketLiteralLeadingAmplitude

/-! Sound jets and the finite enthalpy remainder on the actual second
frequency, using the parent coefficient and phase of the same prefix. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight EulerPacketMovingFrame

set_option maxRecDepth 16500 in
set_option maxHeartbeats 34000000 in
theorem eventually_second_packet_finite_enthalpy_at_frequency (N : ℕ) (hN : 2 ≤ N)
    (Cflow Cnext Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ U Rold Bflow seedTime absolute budget ζ CH R Ucost : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → 1 ≤ R → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext)
        (_center : FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime),
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let X (w : SpaceTime) := Ψ w.1 w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
      P.CommonCostBound Ucost Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
          (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) →
      let freq := outerLayerFrequency z 1
      let quarter := Real.exp (Real.log freq/4)
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      let H (s : Space → ℝ) (x : Space) := fderiv ℝ (gradient (fun y => (1-(s y)^2)/2)) x
      ∀ (t : I) x,
        let base (y : Space) := coeff.C (t,y)
        let sound (y : Space) := (Z (t,y)).snd
        let fast := leadingPacketEnthalpyHessian (normal (t,x)) 1
          (⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (t,x)))
        |sound x-base x| ≤ quarter*(freq^2)⁻¹ ∧
        ‖gradient (sound-base) x‖ ≤ quarter*freq⁻¹ ∧
        |sound x| ≤ quarter ∧ ‖gradient sound x‖ ≤ quarter ∧ ‖fderiv ℝ (gradient sound) x‖ ≤ quarter ∧
        ∃ err : Space →L[ℝ] Space, H sound x-H base x = fast+err ∧
          ‖err‖ ≤ quarter*(freq⁻¹+(freq^2)⁻¹) := by
  obtain ⟨price,hPrice,finite⟩ := exists_first_packet_sound_and_enthalpy_hessian_price N hN
  obtain ⟨C,hC,arrays⟩ := exists_second_packet_inverse_coefficient_readout 2
  let Csp := (1+(2:ℝ)^16*C+Real.log 4)*(1+2*Cflow+Cnext)
  let Dcost := price*Ecap+Csp+8+2*Real.pi
  have hCsp : 0 ≤ Csp := by
    unfold Csp
    positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hPrice₀ := zero_le_one.trans hPrice
  have inclusion : price*Ecap ≤ Dcost ∧ Csp ≤ Dcost ∧ 8 ≤ Dcost ∧ 2*Real.pi ≤ Dcost := by
    unfold Dcost
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mul_nonneg hPrice₀ hEcap,hCsp,Real.pi_pos]
  filter_upwards [eventually_ge_atTop (max 1 (4*(103+7*Dcost)))] with z hz
  have z₁ : 1 ≤ z := (le_max_left _ _).trans hz
  have z₀ := zero_le_one.trans z₁
  have zSq : 1 ≤ z^2 := one_le_pow₀ z₁
  intro μ U Rold Bflow seedTime absolute budget ζ CH R Ucost activationTime child Φ Ψ hμ hR flowCost
    window center T hT I ℓ Y X m₀ normal φ same coeff hτ hn ξ u hu D F F₁ Q Q₁ geom
    a leading Peak old amp P common priceCap peakCap amplitude second freq quarter V Z H
  let S := I ×ˢ (univ : Set Space)
  let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
  let Λ := 1+Bflow+Γ
  have hΓ : 0 ≤ Γ := mul_nonneg hNext (Real.rpow_nonneg (by change 0 ≤ (z^2)^2; positivity) _)
  have hB : 0 ≤ Bflow := by
    obtain ⟨K,hK,hlog,_⟩ := center.1
    exact (Real.log_nonneg hK).trans hlog
  have hΛ : 1 ≤ Λ := by unfold Λ; linarith only [hB,hΓ]
  have hGrand : Λ ≤ (1+2*Cflow+Cnext)*z^2 := by
    have hFast : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul z₀]
      norm_num
    have hNextScale : Γ ≤ Cnext*z^2 := by
      unfold Γ
      rw [hFast]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le z₁ (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
    have flow := flowCost.trans (mul_le_mul_of_nonneg_left (show 1+z^2 ≤ 2*z^2 by linarith only [zSq]) hFlow)
    unfold Λ
    linarith only [flow,hNextScale,zSq]
  let E := Real.exp (Dcost*z^2)
  have oneE : 1 ≤ E := Real.one_le_exp (mul_nonneg ((by norm_num : (0:ℝ) ≤ 8).trans inclusion.2.2.1) (sq_nonneg _))
  have widen {C' : ℝ} (hC' : C' ≤ Dcost) : Real.exp (C'*z^2) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC' (sq_nonneg z))
  have arrayPrice : Real.exp (price*Ucost) ≤ E := calc
    _ ≤ Real.exp ((price*Ecap)*z^2) := Real.exp_le_exp.mpr (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left priceCap hPrice₀)
    _ ≤ E := widen inclusion.1
  have period : 2*Real.pi ≤ E := by
    have hi := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*Real.pi) zSq)
    exact hi.trans ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans (widen inclusion.2.2.2)))
  have width : ℓ⁻¹ ≤ E := by
    unfold ℓ
    rw [← Real.exp_neg,show -(-8*z^2) = 8*z^2 by ring]
    exact widen inclusion.2.2.1
  have freq₁ : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg _) _)
  have quarterPaid : 103*E^7 ≤ quarter := by
    have major : (4*(103+7*Dcost))*z^2 ≤ z*z^2 :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hz) (sq_nonneg z)
    have constant : (103:ℝ) ≤ Real.exp (103*z^2) :=
      (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 103) zSq).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ Real.exp (103*z^2)*E^7 := mul_le_mul_of_nonneg_right constant (pow_nonneg (Real.exp_nonneg _) 7)
      _ = Real.exp ((103+7*Dcost)*z^2) := by unfold E; rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ quarter := by unfold quarter; rw [log_second_packet_frequency_eq z₀]; exact Real.exp_le_exp.mpr (by linarith only [major])
  have soundPaid : 15*E^4 ≤ quarter := (mul_le_mul (by norm_num : (15:ℝ) ≤ 103)
    (pow_le_pow_right₀ oneE (by decide : 4 ≤ 7)) (pow_nonneg (zero_le_one.trans oneE) 4) (by norm_num)).trans quarterPaid
  obtain ⟨K,r,A,L,hK,hr,hA,hL,charged,_,cJets,_,normalJets,_⟩ := arrays hμ hR window center same coeff
  have rate : (1+(2:ℝ)^16*C+Real.log 4)*Λ ≤ Csp*z^2 := by
    unfold Csp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hGrand (by
      positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
  have parentPaid : K*weight 2 A r ≤ E := (first_packet_parent_order_two_cost hK hr hL hΛ charged).trans
    ((Real.exp_le_exp.mpr rate).trans (widen inclusion.2.1))
  have phasePaid : max 1 (K*weight 1 A r) ≤ E := max_le oneE
    ((mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by decide : 1 ≤ 2)) (zero_le_one.trans hK)).trans parentPaid)
  obtain ⟨hφ,hNormal,_,normalNonzero,phase⟩ := center.profile_particles.actual_material_phase hμ window
  have hAamp : ContDiffOn ℝ ∞ a S := (center.profile_particles.literal_second_packet_amplitude hμ window hu geom).2.2.1
  have hGrade : 0 ≤ K*profileTimeFactor L 0 := mul_nonneg (zero_le_one.trans hK)
    (profileTimeFactor_nonneg (zero_le_one.trans hL) _)
  obtain ⟨phaseJets,soundJets⟩ := closed_parent_hessian_spatial_inputs hT hA hr (zero_le_one.trans hK)
    hGrade cJets normalJets coeff.sound_closed hφ hNormal (fun t x => (phase t x).2.2.1)
  have phaseJet (t : I) (x : Space) (i : ℕ) (hi : 1 ≤ i) (h₂ : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ E^i := by
    refine (phaseJets t x i hi h₂).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ?_ i)
    simpa only [profileTimeFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using phasePaid
  have nonzero (w : SpaceTime) (hw : w ∈ S) : coeff.C w ≠ 0 ∧ normal w ≠ 0 := by
    exact ⟨ne_of_gt ((by norm_num : (0:ℝ) < (1/2)/2).trans_le (coeff.lower w)),normalNonzero w hw⟩
  have result := finite P hT freq₁ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z]))
    common amplitude peakCap arrayPrice period width coeff.velocity_closed coeff.sound_closed hAamp hNormal hφ
    nonzero (fun t x => (hasGradientAt_iff_hasFDerivAt.mpr (phase t x).2.2.1).gradient.symm) second phaseJet
    (fun t x => ⟨(soundJets t x).1.trans parentPaid,(soundJets t x).2.1.trans parentPaid,(soundJets t x).2.2.trans parentPaid⟩)
  intro t x base sound fast
  obtain ⟨value,grad,val,gra,hes,err,identity,remainder⟩ := result t x
  have f₀ := zero_le_one.trans freq₁
  exact ⟨value.trans (mul_le_mul_of_nonneg_right soundPaid (inv_nonneg.mpr (sq_nonneg _))),
    grad.trans (mul_le_mul_of_nonneg_right soundPaid (inv_nonneg.mpr f₀)),
    val.trans soundPaid,gra.trans soundPaid,hes.trans soundPaid,err,identity,
    remainder.trans (mul_le_mul_of_nonneg_right quarterPaid
      (add_nonneg (inv_nonneg.mpr f₀) (inv_nonneg.mpr (sq_nonneg _))))⟩

end ChaplyginBlowup.Seed
