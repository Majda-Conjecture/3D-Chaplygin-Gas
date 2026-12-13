import ChaplyginBlowup.NextPacketStateOnFirstCorrectedParent
import ChaplyginBlowup.FirstPacketSelectedChildOnSeedClock

/-! Joint readout of the actual corrected first parent, its ray history,
and the strict state inequality needed in the second finite phase sum. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
theorem SelectedFirstChildOnSeedClock.exists_second_packet_state_margin
    {s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ}
    {Cprofile : ℕ → ℝ} {Cnext Bphys γ εsolver Csolver Cq Dq : ℝ}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {budget μ : ℝ}
    (selected : SelectedFirstChildOnSeedClock s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime
      Dparent E Cprofile Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget μ) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let C := max Ch 96
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ (child : ExactOuterLayer μ z 1) (R : ℝ), 1 ≤ R ∧
      FirstChildOnNextPacketWindow child (S/μ) R
        ((dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))) Cnext ∧
      ExactPhysicalPacketCurvature (S/μ)
        ((C+2*C*(64*Real.exp 6+1)+3)*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow ∧
      SlowPacketHistoryCurvature μ S (6*X^(-(498:ℝ)))
        ((C+2*C*(64*Real.exp 6+1)+3)*outerShearSize z 0*outerShearSize z 1) budget child.flow ∧
      (∀ w ∈ Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space),
        let c := (child.flow.ρ w.1 w.2)⁻¹
        (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
          ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c) ∧
      NextPacketFiniteStateMargins child := by
  intro X z S C d₀ k₀ dLow
  obtain ⟨hμ,_hμ₁,hX,_old,_oldSeed,_initial,_state,_oldHess,_inside,_class,_ray,_target,_height,_theta,
    _sigma,_coupling,_tilt,_time,_hf,R,hR,hf₂,_lower,_upper,child,cert,window,physical,history,_radial,_firstRatio⟩ := selected
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hz₀ : 0 ≤ z := Real.rpow_nonneg (zero_le_one.trans hx) _
  have frame : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx)]
    norm_num
  have hz : 3 ≤ z := by
    by_contra! small
    have cap := pow_le_pow_left₀ hz₀ small.le 4
    rw [frame] at cap
    change 12000 ≤ X at hX
    linarith only [hX,cap]
  have short : child.nextPacketStop ≤ S/μ := window.2.2.2.2.2.1.le
  exact ⟨child,R,hR,window,physical,history,cert.parent_state_margin hf₂ short,
    cert.next_finite_prefix_state hf₂ hz window⟩

end ChaplyginBlowup.Seed
