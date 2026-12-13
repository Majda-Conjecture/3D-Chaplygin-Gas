import ChaplyginBlowup.SecondPacketHistoryOnCorrectedPrefix
import ChaplyginBlowup.SecondPacketCorrectedRadialGeometry
import ChaplyginBlowup.SecondPacketComparisonRadialBudget
import ChaplyginBlowup.PositivePacketMeasuredRadialEnvelope

/-! The corrected second packet and the certified first parent give both
physical comparisons, including the radial budget on the whole seed clock. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Sobolev EulerPacketMovingFrame

private theorem radial_readout_with_coefficients (keep : Bool) {P Q : Prop}
    (coeff : Q) (read : P) : (if keep then Q ∧ P else P) := by
  cases keep with
  | false => exact read
  | true => exact ⟨coeff,read⟩

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 46000000 in
theorem eventually_positive_packet_comparisons_on_corrected_prefix
    (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (Cflow Cnext CH Ecap Er δ : ℝ)
    (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) (hδ : 0 < δ)
    (gradientCost : ℝ) (hGradCost : 0 ≤ gradientCost) (keepCoefficients : Bool := false) :
    ∀ᶠ z : ℝ in atTop,
      ∀ {μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad Rcorr Tbudget : ℝ}
        {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) →
      0 ≤ Tbudget → μ*Tbudget ≤ 1 → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*Uparent ≤ 1 →
      1 ≤ Rmean → Rmean ≤ Real.exp (Er*z^2) → Rcorr ≤ Real.exp (Er*z^2) →
      Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child Uparent Rold Bflow Cnext),
      FirstChildSecondCenterData child Uparent Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) 1 →
      ClosedBackgroundSobolevPath hT (Function.uncurry child.flow.v) 0 →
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
      0 < D.amplitude → Real.log D.amplitude ≤ -(z^4)/32 →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      (∀ (t : I), (t:ℝ) ≤ child.target → amp t = D.amplitude) →
      let freq := outerLayerFrequency z 1
      let Z (w : SpaceTime) := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      ∀ {G dLow Bphys γ Cq Dq CflowNew d Dsound ν Cinv κ₀ Qmax ε Csolver : ℝ} {bLin b : ℕ}
        (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hf : 1 ≤ freq) (hRadius : 1 ≤ Rcorr),
      Dq+4 ≤ (N:ℝ) →
      PreparedPacketCompleteChildOnGraph (d := d) (D := Dsound) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z →
      let r := (ℓ/2)*closedFlowJacobianSup T Φ
      let Cfast := 2*(64*Real.exp 6+1)
      let Jcorr := 6*freq^(-(N:ℝ)+Dq)
      let cOld (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
      let vOld := Function.uncurry child.flow.v
      ∃ A M : ℝ,
        PreparedPacketCompleteChildOnGraphWithComparisons (d := d) (D := Dsound) (ν := ν) (Cinv := Cinv)
          (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
          G dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z
          child.target Tbudget Rmean r A M cOld coeff.C vOld coeff.V ∧
        (let read := ∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space),
          PreparedPacketSpatialRadialDifference T Tbudget (5/4) Rmean Rcorr r A M Jcorr coeff.C cNew coeff.V vNew →
          let Benv (x : ℝ) := A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+
            M*radialPowerEnvelope (5/4) Rmean x+Jcorr*radialPowerEnvelope (5/4) Rcorr x
          let νr := (volume : Measure ℝ).restrict (Ioi 0)
          (∫ x in Ioi (0:ℝ), Benv x) ≤ outerLayerRadialCost (5*(Cfast+3)) z 1 ∧
          eLpNorm Benv 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm Benv 4 νr ≤ ENNReal.ofReal (δ*μ^2) ∧
          ∀ (t : I) x,
            ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
              ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ Benv ‖x‖
         if keepCoefficients then PacketRadialCoefficientBounds μ (z^2) freq r A M ∧ read else read) := by
  obtain ⟨Egeom,hEgeom,geometry⟩ := exists_positive_packet_radial_geometry_cost N hN Cflow Cnext CH Ecap hFlow hNext hEcap
    gradientCost hGradCost
  obtain ⟨C₀,hC₀,readBoth⟩ := exists_preparedPacket_completeChildWithComparisons
  let Lf := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let Kcost := 5+(3:ℝ)^16+Real.log (7+10*(Lf*N*(1+8*N))+144*C₀*N)
  have hKcost : 0 ≤ Kcost := by
    unfold Kcost Lf
    have hk : (1:ℝ) ≤ 7+10*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*N*(1+8*N))+144*C₀*N :=
      (by norm_num : (1:ℝ) ≤ 7).trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    positivity [Real.log_nonneg hk]
  let E := Ecap+Egeom+1
  have hE : 1 ≤ E := by unfold E; linarith only [hEcap,hEgeom]
  filter_upwards [eventually_ge_atTop (1:ℝ), geometry,
    eventually_positive_packet_history_on_corrected_prefix q N Cnext Ecap hNext hEcap,
    eventually_second_packet_comparison_radial_budget Er (Kcost*E) δ hδ,
    eventually_radial_profile_cost (Kcost*E)]
    with z hz readGeom readHistory pay coefficientPaid
  intro μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad Rcorr Tbudget
    activationTime child Φ Ψ hμ hTbudget hClock hμ₁ mach slow hMean rMean rCorr costFlow window center grad
    T hT PcOld PvOld I ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu
    D f f₁ Ggeom Z₁ geom d₀ oldSize earlySize peakSize positive decay a Peak amp P
    hU hUA hBudget peakPay hAmp common historyAmp freq Z G dLow Bphys γ Cq Dq CflowNew d Dsound ν
    Cinv κ₀ Qmax ε Csolver bLin b hLin hb hf hRadius hCut solution
    r Cfast Jcorr cOld vOld
  have withHistory := readHistory hμ hMean positive decay window center PcOld PvOld same coeff P
    hU hUA hBudget common historyAmp hLin hb hf hRadius solution
  obtain ⟨hL,hRadiusPacket,diameter,hXY,hDist,Djet,hFD,hDφ,leading⟩ :=
    readGeom hμ hμ₁ mach slow hMean costFlow window center grad same coeff hu geom oldSize earlySize peakSize
      P hU hUA hBudget peakPay hAmp common
  let W := E*z^2
  let S := I ×ˢ (univ : Set Space)
  have zz : 1 ≤ z^2 := one_le_pow₀ hz
  have w₁ : 1 ≤ W := one_le_mul_of_one_le_of_one_le hE zz
  have widen : Ucost ≤ W := hBudget.trans (mul_le_mul_of_nonneg_right
    (by unfold E; linarith only [hEgeom]) (sq_nonneg z))
  have FDpay : Angle.period*Djet ≤ Real.exp W := hFD.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by unfold E; linarith only [hEcap]) (sq_nonneg z)))
  have phasePay : 1+Djet ≤ Real.exp W := calc
    _ ≤ 2*Real.exp (Egeom*z^2) := (add_le_add
      (Real.one_le_exp (mul_nonneg hEgeom (sq_nonneg z))) hDφ.2).trans_eq (two_mul _).symm
    _ ≤ Real.exp (z^2)*Real.exp (Egeom*z^2) :=
      mul_le_mul_of_nonneg_right (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr zz)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by unfold W E; nlinarith only [mul_nonneg hEcap (sq_nonneg z)])
  have lpos : 0 < ℓ := Real.exp_pos _
  have lsmall : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  obtain ⟨_,_,asmooth,psmooth,_,_,_,_,_,_⟩ := center.profile_particles.literal_second_packet_amplitude hμ window hu geom
  have peak₀ : 0 ≤ Peak := (hAmp ⟨0,le_rfl,hT.le⟩).1.le.trans (hAmp _).2
  have ⟨head,comparison⟩ := readBoth (S₀ := child.target) (Tbudget := Tbudget)
    (Afast := Cfast*μ*Real.exp (z^2)) (Dₐ := Djet) (Dφ := Djet) (F := Angle.period)
    (U := W) (UA := Ugrad) (L := closedFlowJacobianSup T Φ)
    P hT hf (by norm_num) (by norm_num) hRadius hLin hb Y
    hMean hq peak₀ hAmp w₁ (hUA.trans widen) (peakPay.trans (Real.exp_le_exp.mpr widen)) (common.mono widen le_rfl)
    phasePay FDpay (zero_le_one.trans hL) Subset.rfl hXY hDist hRadiusPacket
    coeff.sound_closed coeff.velocity_closed asmooth psmooth
    (Angle.profile_smooth lpos lsmall) (Angle.profile_abs_le lpos lsmall)
    (fun w hw => by
      obtain ⟨_,_,_,da,dφ,_,fast⟩ := leading w.1 hw.1 w.2
      exact ⟨da,dφ,fast⟩) withHistory
  have price : Real.exp (Kcost*W) = Real.exp ((Kcost*E)*z^2) := by rw [mul_assoc]
  have part := head.2.2.1
  have mean := head.2.2.2.1
  change _ ≤ Cfast*μ*Real.exp (z^2)+Real.exp (Kcost*W)*freq⁻¹ at part
  change _ ≤ Real.exp (Kcost*W)*(freq^2)⁻¹ at mean
  rw [price] at part mean
  have six := head.2.2.2.2
  change 6 ≤ Real.exp (Kcost*W) at six
  rw [price] at six
  have coefficient : PacketRadialCoefficientBounds μ (z^2) freq r _ _ :=
    ⟨hRadiusPacket,diameter,Real.exp ((Kcost*E)*z^2),six,by simpa only [one_mul] using coefficientPaid,
      by simpa only [div_eq_mul_inv] using part,by simpa only [div_eq_mul_inv] using mean⟩
  refine ⟨_,_,comparison,?_⟩
  apply radial_readout_with_coefficients keepCoefficients coefficient
  intro cNew vNew radial Benv νr
  have ⟨twoMoments,radialSmall⟩ := pay hμ hμ₁ mach hTbudget hClock hRadiusPacket
    (zero_lt_one.trans_le hMean) (zero_lt_one.trans_le hRadius) diameter rMean rCorr hCut
    (by simpa only [div_eq_mul_inv] using part)
    (by simpa only [div_eq_mul_inv] using mean) radial
  refine ⟨twoMoments,radialSmall,?_⟩
  intro t x
  have sound : (fun y => coeff.C (t,y)) = fun y => cOld (t,y) :=
    funext fun y => coeff.sound_eq ⟨t.property,mem_univ y⟩
  have velocity : (fun y => coeff.V (t,y)) = fun y => vOld (t,y) :=
    funext fun y => coeff.velocity_agree ⟨t.property,mem_univ y⟩
  have point := radial.2.2.2.2.2.2 t x
  change ‖fderiv ℝ ((fun y => cNew (t,y))-(fun y => coeff.C (t,y))) x‖+
    ‖fderiv ℝ ((fun y => vNew (t,y))-(fun y => coeff.V (t,y))) x‖ ≤ Benv ‖x‖ at point
  rw [sound,velocity] at point
  exact point

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 46000000 in
theorem eventually_second_packet_comparisons_on_corrected_prefix
    (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (Cflow Cnext CH Ecap Er δ : ℝ)
    (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
      ∀ {μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad Rcorr Tbudget : ℝ}
        {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
        {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst J (Function.uncurry old₀.flow.v)}
        {Φ Ψ : ℝ → Space ≃ₜ Space} {hμ : 0 < μ}
      {freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst : ℝ}
      {qFirst b₀ bFirst Nfirst : ℕ} {hFreq : 1 ≤ freqFirst} {hRold : 1 ≤ Rold} {hbFirst : 6 ≤ bFirst},
      (cert : IsFirstPacketExactOuterChild ray hμ hFreq hRold qFirst b₀ bFirst hbFirst Nfirst RmeanFirst U Pparent P₀
        Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst child) →
      0 ≤ Tbudget → μ*Tbudget ≤ 1 → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      1 ≤ Rmean → Rmean ≤ Real.exp (Er*z^2) → Rcorr ≤ Real.exp (Er*z^2) →
      Bflow ≤ Cflow*(1+z^2) →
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
      0 < D.amplitude → Real.log D.amplitude ≤ -(z^4)/32 →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      (∀ (t : I), (t:ℝ) ≤ child.target → amp t = D.amplitude) →
      let freq := outerLayerFrequency z 1
      let Z (w : SpaceTime) := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      ∀ {G dLow Bphys γ Cq Dq CflowNew d Dsound ν Cinv κ₀ Qmax ε Csolver : ℝ} {bLin b : ℕ}
        (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hf : 1 ≤ freq) (hRadius : 1 ≤ Rcorr),
      Dq+4 ≤ (N:ℝ) →
      PreparedPacketCompleteChildOnGraph (d := d) (D := Dsound) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z →
      let r := (ℓ/2)*closedFlowJacobianSup T Φ
      let Cfast := 2*(64*Real.exp 6+1)
      let Jcorr := 6*freq^(-(N:ℝ)+Dq)
      let cOld (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
      let vOld := Function.uncurry child.flow.v
      ∃ A M : ℝ,
        PreparedPacketCompleteChildOnGraphWithComparisons (d := d) (D := Dsound) (ν := ν) (Cinv := Cinv)
          (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
          G dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z
          child.target Tbudget Rmean r A M cOld coeff.C vOld coeff.V ∧
        (∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space),
          PreparedPacketSpatialRadialDifference T Tbudget (5/4) Rmean Rcorr r A M Jcorr coeff.C cNew coeff.V vNew →
          let Benv (x : ℝ) := A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+
            M*radialPowerEnvelope (5/4) Rmean x+Jcorr*radialPowerEnvelope (5/4) Rcorr x
          let νr := (volume : Measure ℝ).restrict (Ioi 0)
          (∫ x in Ioi (0:ℝ), Benv x) ≤ outerLayerRadialCost (5*(Cfast+3)) z 1 ∧
          eLpNorm Benv 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm Benv 4 νr ≤ ENNReal.ofReal (δ*μ^2) ∧
          ∀ (t : I) x,
            ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
              ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ Benv ‖x‖) := by
  filter_upwards [eventually_positive_packet_comparisons_on_corrected_prefix q N hq hN Cflow Cnext CH Ecap Er δ
    hFlow hNext hEcap hδ (64*Real.exp 6+3) (by positivity)] with z attach
  intro μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad Rcorr Tbudget
    old₀ child ray Φ Ψ hμ freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst Xfirst Ch εsolverFirst CsolverFirst
    BphysFirst γFirst CqFirst DqFirst qFirst b₀ bFirst Nfirst hFreq hRold hbFirst cert
    hTbudget hClock hμ₁ mach slow hMean rMean rCorr costFlow window center grad T hT I ℓ X Y m₀ normal φ same coeff
    hτ hn ξ u hu D f f₁ Z Z₁ geom d₀ past early peak positive decay a Peak amp P
    hU hUA hBudget peakPay hAmp common oldAmp freq trial G dLow Bphys γ Cq Dq CflowNew d Dsound ν
    Cinv κ₀ Qmax ε Csolver bLin b hLin hb hf hRadius hCut solution
  obtain ⟨_,_,_,⟨Pc⟩,⟨Pv⟩⟩ := cert.closed_background_paths_on_next_window window
  have cover : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  exact attach hμ hTbudget hClock hμ₁ mach cover hMean rMean rCorr costFlow window center
    (grad.on_closed_packet_slices hμ window) Pc Pv same coeff hu geom past early peak positive decay P
    hU hUA hBudget peakPay hAmp common oldAmp hLin hb hf hRadius hCut solution

end ChaplyginBlowup.Seed
