import ChaplyginBlowup.SecondPacketCorrectedRadialGeometry
import ChaplyginBlowup.SoundProfileClosedCenterGradientError
import ChaplyginBlowup.PreparedPacketPhysicalRadialCommonCost
import ChaplyginBlowup.SecondPacketScheduledHistoryCost

/-! The prepared second wave has the manuscript's exact center matrix.
The higher finite profiles pay the quarter-frequency center allowance. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
theorem eventually_positive_packet_finite_center_readout
    (N : ℕ) (hN : 2 ≤ N) (Cflow Cnext CH Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (hEcap : 0 ≤ Ecap) (gradientCost : ℝ) (hGradCost : 0 ≤ gradientCost) :
    ∀ᶠ z : ℝ in atTop,
      ∀ {μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad : ℝ}
        {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*Uparent ≤ 1 →
      1 ≤ Rmean → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child Uparent Rold Bflow Cnext),
      FirstChildSecondCenterData child Uparent Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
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
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let freq := outerLayerFrequency z 1
      let Q := Real.exp (Real.log freq/4)
      let S := I ×ˢ (univ : Set Space)
      let V (w : SpaceTime) := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      let t₁ : I := ⟨child.nextPacketTarget,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
      4 ≤ Q ∧ Q^4 = freq ∧ μ⁻¹ ≤ Q ∧ ContDiffOn ℝ ∞ V S ∧
      (∀ (t : I),
        φ (t,0) = 0 ∧ HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (normal (t,0))) 0 ∧
        a (t,0) = (μ*D.amplitude) • u 0 (μ*t) ∧
        let fast := (fderiv ℝ (fun x => φ (t,x)) 0).smulRight
          (deriv (Angle.profile ℓ) (freq*φ (t,0)) • a (t,0))
        ‖fderiv ℝ (fun x => (V (t,x)).fst) 0-fderiv ℝ (child.flow.v t) 0-fast‖ ≤ Q/freq) ∧
      D.amplitude*(‖normal (t₁,0)‖*‖u 0 (μ*t₁)‖)/ℓ = outerShearSize z 2 := by
  obtain ⟨Egeom,hEgeom,readGeom⟩ :=
    exists_positive_packet_radial_geometry_cost N (one_le_two.trans hN) Cflow Cnext CH Ecap hFlow hNext hEcap
      gradientCost hGradCost
  let B := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*N*(1+8*N)
  let K := 5+(3:ℝ)^16+Real.log (7+10*B)
  let E := Ecap+Egeom+1
  have hB : 0 ≤ B := by unfold B; positivity
  have hK : 0 ≤ K := by
    unfold K
    have hc : 1 ≤ 7+10*B := by linarith only [hB]
    positivity [Real.log_nonneg hc]
  have hE : 1 ≤ E := by unfold E; linarith only [hEcap,hEgeom]
  filter_upwards [eventually_ge_atTop (max 16 (4*K*E)),readGeom] with z hz geometry
  intro μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad activationTime child Φ Ψ
    hμ hμ₁ mach slow hRm flowCost window center grad T hT I ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu
    D F F₁ Z Z₁ geom d₀ oldSize earlySize peakSize a Peak amp P hu₁ hUA ucap peakPay hAmp common
    freq Q S V t₁
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans ((le_max_left _ _).trans hz)
  have hz₀ := zero_le_one.trans hz₁
  have zz : 1 ≤ z^2 := one_le_pow₀ hz₁
  have logFreq : Real.log freq = z^3 := log_second_packet_frequency_eq hz₀
  have hf : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg z) _)
  have hf₀ := zero_lt_one.trans_le hf
  have qFour : 4 ≤ Q := by
    have raw : 16 ≤ z^3 := ((le_max_left _ _).trans hz).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ 3))
    have h : 4 ≤ Real.log freq/4 := by rw [logFreq]; linarith only [raw]
    exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have qFreq : Q^4 = freq := by
    unfold Q
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (4:ℝ)*(Real.log freq/4) = Real.log freq by ring,Real.exp_log hf₀]
  have powMach : z^(3/2:ℝ) ≤ z^3 := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hz₁ (by norm_num : (3:ℝ)/2 ≤ 3)
  have qMach : μ⁻¹ ≤ Q := mach.trans (Real.exp_le_exp.mpr (by
    rw [logFreq]
    exact div_le_div_of_nonneg_right powMach (by norm_num)))
  have lpos : 0 < ℓ := Real.exp_pos _
  have lsmall : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  obtain ⟨_,_,_,_,_,Djet,_,dφ,lead⟩ :=
    geometry hμ hμ₁ mach slow hRm flowCost window center grad same coeff hu geom oldSize earlySize peakSize
      P hu₁ hUA ucap peakPay hAmp common
  obtain ⟨_,amplitudeNorm,asmooth,psmooth,_,_,_,_,_,_⟩ :=
    center.profile_particles.literal_second_packet_amplitude hμ window hu geom
  have centerPhase := (center.profile_particles.actual_material_phase hμ window).2.2.2.2
  have zeroPhase (t : ℝ) (ht : t ∈ I) : φ (t,0) = 0 := (centerPhase ⟨t,ht⟩ 0).1
  have derivativeCap (t : ℝ) (ht : t ∈ Ioo 0 T) : ‖fderiv ℝ φ (t,0)‖ ≤ Djet :=
    (lead t ht 0).2.2.2.2.1
  have peak₀ : 0 ≤ Peak := (hAmp ⟨0,le_rfl,hT.le⟩).1.le.trans (hAmp _).2
  obtain ⟨smooth,finite⟩ := P.closed_center_spatial_velocity_error hN hT hf peak₀ hAmp
    (coeff.velocity_closed.prodMk coeff.sound_closed) psmooth asmooth
    (Angle.profile_smooth lpos lsmall) (Angle.profile_at_zero _) zeroPhase derivativeCap
  let W := E*z^2
  have w₁ : 1 ≤ W := one_le_mul_of_one_le_of_one_le hE zz
  have widen : Ucost ≤ W := ucap.trans (mul_le_mul_of_nonneg_right
    (by unfold E; linarith only [hEgeom]) (sq_nonneg z))
  have phasePay : 1+Djet ≤ Real.exp W := calc
    _ ≤ 2*Real.exp (Egeom*z^2) := (add_le_add
      (Real.one_le_exp (mul_nonneg hEgeom (sq_nonneg z))) dφ.2).trans_eq (two_mul _).symm
    _ ≤ Real.exp (z^2)*Real.exp (Egeom*z^2) :=
      mul_le_mul_of_nonneg_right (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr zz)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by unfold W E; nlinarith only [mul_nonneg hEcap (sq_nonneg z)])
  let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
  let C := ((Finset.Icc 2 N).card:ℝ)*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*
    DerivativeWeight.weight 1 P.A P.r)
  have C₀ : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT peak₀ hAmp).2.1
  have readCost := (P.physicalRadialCoefficient_le_of_commonCost (C₀ := 0) (Fd := 0)
    w₁ (hUA.trans widen) peak₀ (peakPay.trans (Real.exp_le_exp.mpr widen)) le_rfl
    (common.mono widen le_rfl) phasePay (Real.exp_nonneg _)).2.2.1
  have payC : (10*C)*(1+Djet) ≤ Real.exp (K*W) := by
    dsimp only [K,B]
    simpa only [zero_add,zero_mul,mul_zero,add_zero] using readCost
  have payQ : Real.exp (K*W) ≤ Q := by
    apply Real.exp_le_exp.mpr
    rw [logFreq]
    have x := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hz) (sq_nonneg z)
    unfold W
    nlinarith only [x]
  have size : (5*C)*(1+Djet)*freq⁻¹ ≤ Q/freq := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 10) C₀) (add_nonneg zero_le_one dφ.1)).trans
      (payC.trans payQ)) (inv_nonneg.mpr hf₀.le)
  have cut : ManuscriptPacketCutoff.scaledSpatialCutoff ℓ 0 = 1 :=
    (ManuscriptPacketCutoff.scaledSpatialCutoff_properties lpos).2.2.1 0
      (by rw [norm_zero]; positivity)
  refine ⟨qFour,qFreq,qMach,smooth,?_,?_⟩
  · intro t
    have oldEq : (fun y => coeff.V (t,y)) = child.flow.v t :=
      funext fun y => coeff.velocity_agree ⟨t.property,mem_univ y⟩
    have hFinite := (finite t t.property).trans size
    rw [oldEq] at hFinite
    refine ⟨(centerPhase t 0).1,(centerPhase t 0).2.2.1,?_,hFinite⟩
    unfold a Y
    rw [(center.2.2.1 t t.property).2,cut,mul_one]
  · change D.amplitude*(‖normal (child.nextPacketTarget,0)‖*‖u 0 (μ*child.nextPacketTarget)‖)/ℓ = _
    rw [amplitudeNorm]
    change ℓ*outerShearSize z 2/ℓ = _
    field_simp [lpos.ne']

set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
theorem eventually_second_packet_finite_center_readout
    (N : ℕ) (hN : 2 ≤ N) (Cflow Cnext CH Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
      ∀ {μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad : ℝ}
        {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
        {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst J (Function.uncurry old₀.flow.v)}
        {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      1 ≤ Rmean → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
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
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let freq := outerLayerFrequency z 1
      let Q := Real.exp (Real.log freq/4)
      let S := I ×ˢ (univ : Set Space)
      let V (w : SpaceTime) := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      let t₁ : I := ⟨child.nextPacketTarget,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
      4 ≤ Q ∧ Q^4 = freq ∧ μ⁻¹ ≤ Q ∧ ContDiffOn ℝ ∞ V S ∧
      (∀ (t : I),
        φ (t,0) = 0 ∧ HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (normal (t,0))) 0 ∧
        a (t,0) = (μ*D.amplitude) • u 0 (μ*t) ∧
        let fast := (fderiv ℝ (fun x => φ (t,x)) 0).smulRight
          (deriv (Angle.profile ℓ) (freq*φ (t,0)) • a (t,0))
        ‖fderiv ℝ (fun x => (V (t,x)).fst) 0-fderiv ℝ (child.flow.v t) 0-fast‖ ≤ Q/freq) ∧
      D.amplitude*(‖normal (t₁,0)‖*‖u 0 (μ*t₁)‖)/ℓ = outerShearSize z 2 := by
  filter_upwards [eventually_positive_packet_finite_center_readout N hN Cflow Cnext CH Ecap hFlow hNext hEcap
    (64*Real.exp 6+3) (by positivity)] with z read
  intro μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad old₀ child ray Φ Ψ
    hμ hμ₁ mach slow hRm flowCost window center grad T hT I ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu
    D F F₁ Z Z₁ geom d₀ past early peak a Peak amp P
  have cover : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  exact read hμ hμ₁ mach cover hRm flowCost window center (grad.on_closed_packet_slices hμ window)
    same coeff hu geom past early peak P

end ChaplyginBlowup.Seed
