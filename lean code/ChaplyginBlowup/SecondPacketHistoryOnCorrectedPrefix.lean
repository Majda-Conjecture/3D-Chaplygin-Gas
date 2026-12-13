import ChaplyginBlowup.PreparedPacketCompleteChildWithHistory
import ChaplyginBlowup.SecondPacketCompletedPrefixCorrectionInputs
import ChaplyginBlowup.FirstChildClosedBackgroundPathsOnNextWindow
import ChaplyginBlowup.SecondPacketScheduledHistoryCost

/-! Attach the old-time Sobolev comparison to the already selected second
Newton child. Refine the measured derivative arrays without changing its
finite graph, correction, or physical velocity and sound speed. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Sobolev EulerPacketMovingFrame

set_option synthInstance.maxHeartbeats 1200000 in
set_option maxRecDepth 18500 in
set_option maxHeartbeats 40000000 in
theorem eventually_positive_packet_history_on_corrected_prefix
    (q N : ℕ) (Cnext Ecap : ℝ) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad α Rcorr : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) →
      1 ≤ Rmean → 0 < α → Real.log α ≤ -(z^4)/32 →
      ∀ (window : FirstChildOnNextPacketWindow child Uparent Rold Bflow Cnext),
      FirstChildSecondCenterData child Uparent Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) 1 →
      ClosedBackgroundSobolevPath hT (Function.uncurry child.flow.v) 0 →
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {K : Set Space} {amp : I → ℝ} {lead : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp lead),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → P.CommonCostBound Ucost Ugrad →
      (∀ (t : I), (t:ℝ) ≤ child.target → amp t = α) →
      let freq := outerLayerFrequency z 1
      let Z (w : SpaceTime) : SoundState := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      ∀ {G dLow Bphys γ Cq Dq Cflow d D ν Cinv κ₀ Qmax ε Csolver : ℝ} {bLin b : ℕ}
        (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hf : 1 ≤ freq) (hRadius : 1 ≤ Rcorr),
      PreparedPacketCompleteChildOnGraph (d := d) (D := D) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z →
      PreparedPacketCompleteChildOnGraphWithHistory (d := d) (D := D) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z
        child.target (fun w => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v) := by
  obtain ⟨C,hC,arrays⟩ := exists_second_packet_prefix_correction_coefficients
  let E := 1+Ecap+C*(1+Cnext)
  have hE : 1 ≤ E := by
    unfold E
    linarith only [hEcap,mul_nonneg hC.le (by linarith only [hNext] : 0 ≤ 1+Cnext)]
  let κ := preparedPacket_historyCoefficient q N
  have hκ : 0 ≤ κ := by unfold κ preparedPacket_historyCoefficient; positivity
  let L := max (4*κ*E) (max (4*(Real.log 12+2*0)*E) q)
  let F := ((2:ℝ)^(q+1)*(2:ℝ)^q)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3))/angularFourierFactor
  have hL : 0 ≤ L := le_trans (mul_nonneg (mul_nonneg (by norm_num) hκ) (zero_le_one.trans hE)) (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (max 1 (max 4 F)),eventually_ge_atTop (L^2),
    eventually_second_packet_history_and_center_cost E κ 0 hκ le_rfl] with z hz hzL payment
  intro μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad α Rcorr activationTime child
    Φ Ψ hμ hMean hα hDecay window center T hT PcOld PvOld I X Y m₀ normal φ same coeff old K amp lead P
    hU hUA hCost common ampOld freq Z G dLow Bphys γ Cq Dq Cflow d D ν Cinv κ₀ Qmax ε Csolver
    bLin b hLin hb hf hRadius solution
  let W := E*z^2
  let slab := I ×ˢ (univ : Set Space)
  have hz₁ : 1 ≤ z := (le_max_left _ _).trans hz
  have hz₀ := zero_le_one.trans hz₁
  have zz : 1 ≤ z^2 := one_le_pow₀ hz₁
  have w₁ : 1 ≤ W := one_le_mul_of_one_le_of_one_le hE zz
  have capE : Ecap ≤ E := by
    unfold E
    linarith only [mul_nonneg hC.le (by linarith only [hNext] : 0 ≤ 1+Cnext)]
  have wage : Ucost ≤ W := hCost.trans (mul_le_mul_of_nonneg_right capE (sq_nonneg z))
  have γcap : Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cnext*z^2 := by
    have hpow : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hz₀]
      norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz₁ (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
  obtain ⟨H,A,r,Q,hH,hA,hr,charge,qMean,qOsc,_,_,price,oldSmooth,phaseSmooth,normalSmooth,timeSmooth,
    phaseDer,timeDer,_,_,normalJet,timeJet,_,_,_⟩ := arrays hμ hMean window center same coeff P common
  have hPaid : 1+C*(1+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ≤ W := calc
    _ ≤ z^2+C*(z^2+Cnext*z^2) := add_le_add zz (mul_le_mul_of_nonneg_left (add_le_add zz γcap) hC.le)
    _ = (1+C*(1+Cnext))*z^2 := by ring
    _ ≤ W := mul_le_mul_of_nonneg_right (by unfold E; linarith only [hEcap]) (sq_nonneg z)
  have logH : Real.log H ≤ W := by linarith only [charge,hA,Real.log_nonneg hr,hPaid]
  have Hprice : H ≤ Real.exp W :=
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp logH
  have hUA' : max Ugrad (1+A) ≤ W := max_le (hUA.trans wage)
    (by linarith only [charge,Real.log_nonneg hH,Real.log_nonneg hr,hPaid])
  have price' : Q.CommonCostBound W (max Ugrad (1+A)) := price.mono
    (max_le wage (by linarith only [charge,hA,Real.log_nonneg hH,hPaid])) le_rfl
  have Lsqrt : L ≤ Real.sqrt z := (Real.le_sqrt hL hz₀).mpr hzL
  obtain ⟨hHistory,_,hAlpha⟩ := payment q w₁ le_rfl hα hDecay (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) Lsqrt
  have logFreq : Real.log freq = z^3 := log_second_packet_frequency_eq hz₀
  have freqGate : max 4 F ≤ freq := by
    have hz₃ : z ≤ z^3 := by simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ 3)
    refine ((le_max_right _ _).trans hz).trans (hz₃.trans ?_)
    calc
      _ = Real.log freq := logFreq.symm
      _ ≤ Real.exp (Real.log freq) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      _ = freq := Real.exp_log (zero_lt_one.trans_le hf)
  have hS : 0 ≤ child.target := window.1.le
  have hST : child.target ≤ T := window.2.1.le.trans window.2.2.2.2.1.le
  have oldEq (w : SpaceTime) (hw : w ∈ Icc 0 child.target ×ˢ (univ : Set Space)) :
      (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹) = old w := by
    have hw' : w ∈ slab := ⟨⟨hw.1.1,hw.1.2.trans hST⟩,hw.2⟩
    exact (Prod.ext (coeff.velocity_agree hw') (coeff.sound_eq hw')).symm
  have history := PreparedPacketCompleteChildOnGraph.with_exactPhysicalHistory (Ξ := κ*W) (Lhist := 1)
    Q w₁ hUA' price' hT hT hS hST hST hf ((le_max_left _ _).trans freqGate)
    (by norm_num : (1:ℝ) < 5/4) (by norm_num) hRadius hLin hb hα PcOld PvOld
    (fun w => -⟪normal w,coeff.V w⟫_ℝ) (fun _ => H) (fun _ => H)
    (fun _ => zero_le_one.trans hH) (fun _ => zero_le_one.trans hH) Hprice
    oldEq (fun t => ampOld ⟨t.1,t.2.1,t.2.2.trans hST⟩ t.2.2)
    phaseSmooth normalSmooth timeSmooth phaseDer timeDer normalJet timeJet
    (by rw [one_mul]) (by simpa only [one_mul] using hAlpha)
    (by change κ*W ≤ (1/4:ℝ)*Real.log freq; linarith only [hHistory]) ((le_max_right _ _).trans freqGate)
    (by simpa only [qMean,qOsc] using solution)
  simpa only [Z,qMean,qOsc] using history

set_option synthInstance.maxHeartbeats 1200000 in
set_option maxRecDepth 18500 in
set_option maxHeartbeats 40000000 in
theorem eventually_second_packet_history_on_corrected_prefix
    (q N : ℕ) (Cnext Ecap : ℝ) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad α Rcorr : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst J (Function.uncurry old₀.flow.v)}
      {Φ Ψ : ℝ → Space ≃ₜ Space} {hμ : 0 < μ}
      {freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst : ℝ}
      {qFirst b₀ bFirst Nfirst : ℕ} {hFreq : 1 ≤ freqFirst} {hRold : 1 ≤ Rold} {hbFirst : 6 ≤ bFirst},
      (cert : IsFirstPacketExactOuterChild ray hμ hFreq hRold qFirst b₀ bFirst hbFirst Nfirst RmeanFirst U Pparent P₀
        Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst child) →
      1 ≤ Rmean → 0 < α → Real.log α ≤ -(z^4)/32 →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {K : Set Space} {amp : I → ℝ} {lead : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp lead),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → P.CommonCostBound Ucost Ugrad →
      (∀ (t : I), (t:ℝ) ≤ child.target → amp t = α) →
      let freq := outerLayerFrequency z 1
      let Z (w : SpaceTime) : SoundState := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
        (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      ∀ {G dLow Bphys γ Cq Dq Cflow d D ν Cinv κ₀ Qmax ε Csolver : ℝ} {bLin b : ℕ}
        (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hf : 1 ≤ freq) (hRadius : 1 ≤ Rcorr),
      PreparedPacketCompleteChildOnGraph (d := d) (D := D) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z →
      PreparedPacketCompleteChildOnGraphWithHistory (d := d) (D := D) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4) hRadius q bLin b N hLin hb Z
        child.target (fun w => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v) := by
  filter_upwards [eventually_positive_packet_history_on_corrected_prefix q N Cnext Ecap hNext hEcap] with z attach
  intro μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad α Rcorr old₀ child ray Φ Ψ hμ
    freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst Xfirst Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst
    DqFirst qFirst b₀ bFirst Nfirst hFreq hRold hbFirst cert hMean hα hDecay window center T hT I X Y m₀ normal φ
    same coeff old K amp lead P hU hUA hCost common ampOld freq Z G dLow Bphys γ Cq Dq Cflow d D ν Cinv κ₀ Qmax ε
    Csolver bLin b hLin hb hf hRadius solution
  obtain ⟨_,_,_,⟨Pc⟩,⟨Pv⟩⟩ := cert.closed_background_paths_on_next_window window
  exact attach hμ hMean hα hDecay window center Pc Pv same coeff P hU hUA hCost common ampOld hLin hb hf hRadius solution

end ChaplyginBlowup.Seed
