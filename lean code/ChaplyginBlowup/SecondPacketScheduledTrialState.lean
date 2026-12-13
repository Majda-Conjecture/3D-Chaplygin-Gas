import ChaplyginBlowup.SecondPacketClosedInverseBackground
import ChaplyginBlowup.NextPacketStateOnFirstCorrectedParent

/-! The next literal finite sum has the strict state margins on the
same ambient representative used by the mean inverse and correction. -/

noncomputable section
open Set Finset
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 14500 in
set_option maxHeartbeats 19000000 in
theorem FirstChildSecondCenterData.scheduled_trial_state
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {Rmean Peak Ucost Ugrad P₀ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (hz : 3 ≤ z) (hP₀ : 2 ≤ P₀) :
    let T := child.nextPacketStop
    let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (w : SpaceTime) := Ψ w.1 w.2
    let f := outerLayerFrequency z 1
    ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
    let W (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
    ∀ {N : ℕ} {normal amplitude : SpaceTime → Space}
      {K : Set Space} {φ : SpaceTime → ℝ} {amp : I → ℝ} {angle : ℝ → ℝ},
    ∀ (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K W φ amp
      (fun w => (angle w.2 • amplitude w.1,0))),
    2 ≤ N → 0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
    1 ≤ Ucost → Peak ≤ Real.exp Ucost → P.CommonCostBound Ucost Ugrad → Ugrad ≤ Ucost →
    4*(20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*Ucost ≤ Real.log f →
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bstate := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Z (w : SpaceTime) := W w+∑ i ∈ Finset.Icc 1 N, (f⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph f φ w))
    (∀ w ∈ S, (1/2:ℝ)+2*(1/64) ≤ coeff.C w ∧ coeff.C w ≤ 2-2*(1/64) ∧
      ‖coeff.V w‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*coeff.C w) ∧
    (N:ℝ)*Bstate*f⁻¹ ≤ 1/64 ∧ (∀ w ∈ S, ‖(Z w).fst‖+1 ≤ P₀) ∧
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), EqOn (fun w => (v w,c w)) Z S →
      (∀ w ∈ S, (1/2:ℝ)+1/64 ≤ c w ∧ c w ≤ 2-1/64 ∧
        ‖v w‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c w) ∧
      (∀ w ∈ S, (1/2:ℝ) ≤ c w ∧ c w ∈ Icc P₀⁻¹ P₀) := by
  intro T hT I S X f coeff W N normal amplitude K φ amp angle P hN hPeak hAmp hU hPeakU hCost hGrad gate
    Bword Bstate Z
  obtain ⟨hf,freqSmall⟩ := second_packet_quarter_frequency_pays_state_margin hz
  have paid := (P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hGrad).2.2.2.2 hf gate
  have close : (N:ℝ)*Bstate*f⁻¹ ≤ 1/64 :=
    preparedPacket_stateDistance_le_of_quarter_frequency paid.1 paid.2.1
      (by norm_num : (0:ℝ) < 1/64) paid.2.2.2.1
        (by simpa only [show ((1/64:ℝ))⁻¹ = 64 by norm_num] using freqSmall)
  have old (w : SpaceTime) (hw : w ∈ S) :
      (1/2:ℝ)+2*(1/64) ≤ coeff.C w ∧ coeff.C w ≤ 2-2*(1/64) ∧
        ‖coeff.V w‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*coeff.C w := by
    simpa only [coeff.sound_eq hw,coeff.velocity_agree hw,Function.uncurry_def] using center.2.2.2.2.1 w hw
  have new (c : SpaceTime → ℝ) (v : SpaceTime → Space) (h : EqOn (fun w => (v w,c w)) Z S) :=
    P.phaseGraph_trialState_from_parentMargins hT hf hN hPeak hAmp
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/64)
      (by simpa only [show ((1/2:ℝ))⁻¹ = 2 by norm_num] using hP₀) hP₀ c v h old close
  have actual := (new (Prod.snd ∘ Z) (Prod.fst ∘ Z) (fun _ _ => rfl)).1
  refine ⟨old,close,fun w hw => ?_,new⟩
  have bound := actual w hw
  change (1/2:ℝ)+1/64 ≤ (Z w).snd ∧ (Z w).snd ≤ 2-1/64 ∧
    ‖(Z w).fst‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*(Z w).snd at bound
  linarith only [bound.2.1,bound.2.2,hP₀]

end ChaplyginBlowup.Seed
