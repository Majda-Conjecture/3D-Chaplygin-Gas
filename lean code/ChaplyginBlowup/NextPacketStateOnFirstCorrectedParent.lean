import ChaplyginBlowup.FirstCorrectedChildStateMargin
import ChaplyginBlowup.PreparedPacketTrialStateFromPrefix
import ChaplyginBlowup.SoundProfileClosedStateCost
import ChaplyginBlowup.FirstPacketNextParentOnActualWindow

/-! State margins on a second packet prepared from the actual first
child. Its finite sum and the representative use the same parent,
prefix, closed time interval, phase and prescribed frequency. -/

noncomputable section
open Set Finset
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem second_packet_quarter_frequency_pays_state_margin {z : ℝ} (hz : 3 ≤ z) :
    1 ≤ outerLayerFrequency z 1 ∧ (64:ℝ) ≤ Real.exp (Real.log (outerLayerFrequency z 1)/4) := by
  have hz₀ : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 3).trans hz
  have logf : Real.log (outerLayerFrequency z 1) = z^3 := by
    change Real.log (Real.exp ((z^2)^(3/2:ℝ))) = z^3
    rw [Real.log_exp,← Real.rpow_natCast,← Real.rpow_mul hz₀]
    norm_num [Real.rpow_ofNat]
  have cube : 27 ≤ z^3 := (by norm_num : (27:ℝ) = 3^3).le.trans
    (pow_le_pow_left₀ (by norm_num) hz 3)
  have six : (64:ℝ) ≤ Real.exp 6 := calc
    _ = (2:ℝ)^6 := by norm_num
    _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨Real.one_le_exp (Real.rpow_nonneg (sq_nonneg z) _),?_⟩
  rw [logf]
  exact six.trans (Real.exp_le_exp.mpr (by linarith only [cube]))

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 11000 in
/-- K's state conclusion for every second prefix on this actual parent
whose common cost satisfies the scheduled logarithmic inequality. -/
def NextPacketFiniteStateMargins {μ z : ℝ} (child : ExactOuterLayer μ z 1) : Prop :=
  ∀ {aw Rnext Peak cost derivativeCost Pnext : ℝ} {M : ℕ}
    {flow normal amplitude : SpaceTime → Space} {support : Set Space}
    {phase : SpaceTime → ℝ} {profile : ℝ → ℝ} {amp : Icc (0:ℝ) child.nextPacketStop → ℝ}
    (P : ClosedSoundProfilePrefix child.nextPacketStop aw Rnext M M flow normal support
      (fun w => (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹)) phase amp
      (fun w => (profile w.2 • amplitude w.1,0)))
    (_hM : 2 ≤ M) (_hPeak : 0 ≤ Peak) (_hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (_hU : 1 ≤ cost) (_hPeakU : Peak ≤ Real.exp cost) (_caps : P.CommonCostBound cost derivativeCost)
    (_hCost : derivativeCost ≤ cost) (_hParam : 2 ≤ Pnext)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    let f := outerLayerFrequency z 1
    let slab := Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space)
    let Z (w : SpaceTime) : SoundState := (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹)+
      ∑ i ∈ Finset.Icc 1 M, (f⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph f phase w))
    4*(20+5*(M:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*cost ≤ Real.log f →
    EqOn (fun w => (v w,c w)) Z slab →
    (∀ w ∈ slab, (1/2:ℝ)+1/64 ≤ c w ∧ c w ≤ 2-1/64 ∧
      ‖v w‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c w) ∧
    (∀ w ∈ slab, (1/2:ℝ) ≤ c w ∧ c w ∈ Icc Pnext⁻¹ Pnext)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 17000000 in
/-- A quarter-frequency trial leaves half the strict pointwise margin of
its own exact parent, on the entire closed trial window. -/
theorem next_finite_prefix_state_of_parent_margins {μ z : ℝ} {child : ExactOuterLayer μ z 1}
    (hz : 3 ≤ z) (hT : 0 < child.nextPacketStop)
    (state : ∀ w ∈ Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space),
      let c := (child.flow.ρ w.1 w.2)⁻¹
      (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
        ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c) :
    NextPacketFiniteStateMargins child := by
  intro aw Rnext Peak cost derivativeCost Pnext M flow normal amplitude support phase profile amp P
    hM hPeak hAmp hU hPeakU caps hCost hParam c v f slab Z gate same
  obtain ⟨hFreq,fixed⟩ := second_packet_quarter_frequency_pays_state_margin hz
  have paid := (P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU caps hCost).2.2.2.2 hFreq gate
  have close := preparedPacket_stateDistance_le_of_quarter_frequency paid.1 paid.2.1
    (by norm_num : (0:ℝ) < 1/64) paid.2.2.2.1 (by simpa only [show ((1/64:ℝ))⁻¹ = 64 by norm_num] using fixed)
  exact P.phaseGraph_trialState_from_parentMargins hT hFreq hM hPeak hAmp
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/64)
    (by simpa only [show ((1/2:ℝ))⁻¹ = 2 by norm_num] using hParam) hParam c v same
    state close

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 17000000 in
theorem IsFirstPacketExactOuterChild.next_finite_prefix_state
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    {child : ExactOuterLayer μ z 1}
    (selected : IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N
      Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (hf₂ : 2 ≤ freq) (hz : 3 ≤ z) {Bflow Cnext : ℝ}
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext) :
    NextPacketFiniteStateMargins child :=
  next_finite_prefix_state_of_parent_margins hz window.2.2.2.2.2.2.1.positiveTime
    (selected.parent_state_margin hf₂ window.2.2.2.2.2.1.le)

end ChaplyginBlowup.Seed
