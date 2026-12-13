import ChaplyginBlowup.FirstChildSecondPacketParticleHistory
import ChaplyginBlowup.SelectedFirstChildSecondPacketState

/-! At one chosen Mach number the true second-packet parent has its
strict state slack and a positive coercive history on its very own particles. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 25000000 in
theorem SelectedFirstChildOnSeedClock.exists_second_packet_particle_history
    {s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ}
    {Cprofile : ℕ → ℝ} {Cnext Bphys γ εsolver Csolver Cq Dq : ℝ}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {budget μ : ℝ}
    (selected : SelectedFirstChildOnSeedClock s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime
      Dparent E Cprofile Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget μ)
    (small : budget ≤ 1) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let seedTime := 6*X^(-(498:ℝ))
    let C := max Ch 96
    let C_H := C+2*C*(64*Real.exp 6+1)+3
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    let Bflow := (dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))
    ∃ (child : ExactOuterLayer μ z 1) (R : ℝ), 1 ≤ R ∧
      FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext ∧
      ExactPhysicalPacketCurvature (S/μ) (C_H*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow ∧
      (∀ w ∈ Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space),
        let c := (child.flow.ρ w.1 w.2)⁻¹
        (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
          ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c) ∧
      NextPacketFiniteStateMargins child ∧
      FirstChildSecondPacketHistory child (S/μ) R Bflow Cnext seedTime
        (C_H*outerShearSize z 0*outerShearSize z 1) budget := by
  intro X z S seedTime C C_H d₀ k₀ dLow Bflow
  obtain ⟨child,R,hR,window,physical,history,parent,finite⟩ := selected.exists_second_packet_state_margin
  obtain ⟨hμ,_hμ₁,_hX,_old,_seed,_initial,_state,_hess,inside,_other⟩ := selected
  have seedClock : S ≤ seedTime := ((div_lt_div_iff_of_pos_right hμ).mp inside).le
  exact ⟨child,R,hR,window,physical,parent,finite,window.particle_history physical history hμ seedClock small⟩

end ChaplyginBlowup.Seed
