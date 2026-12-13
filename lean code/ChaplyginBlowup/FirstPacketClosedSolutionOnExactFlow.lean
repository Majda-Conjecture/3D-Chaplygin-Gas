import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius
import ChaplyginBlowup.SeedClosedNewtonSolutionFromNormalizedReadout

/-! Identify the correction in Lu's closed-solution type with the exact
field already selected by the first packet's Newton graph. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 12000000 in
theorem FirstPacketExactStateFlowAtRadius.closed_newton_solution_on_field
    {T freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {Z₀ : SpaceTime → SoundState} {corrected : Flow}
    {Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ}
    (data : FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z₀ corrected
      Cinv κ₀ Qmax ε C Bphys γ Cq Dq) :
    ∃ correction : ClosedSeedNewtonSolution Z₀ T (5/4) R (freq^(-(N:ℝ)+Dq)) q,
      correction.flow = corrected ∧ Dq+(q:ℝ)+20 ≤ N := by
  obtain ⟨_slices,_base,_rep,_reflection,_finite,_joint,_trial,_z,u,U,ζ,identity,solves,initial,
    decay,spatial,parity,range,_six,order,_history,_gate,_price,_accuracy,_constraint,_trace,
    smooth,time,diff,jet,weak,sob,point,_geom⟩ := data
  obtain ⟨correction,same⟩ := ClosedSeedNewtonSolution.of_normalized_physical_readout hT u U ζ identity solves initial parity
    range smooth time diff jet weak sob point decay spatial
  exact ⟨correction,same,order⟩

end ChaplyginBlowup.Seed
