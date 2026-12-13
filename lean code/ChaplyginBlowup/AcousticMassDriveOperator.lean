import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.AcousticDriveLinearTrace
import ChaplyginBlowup.PhysicalWeightedNeumann

/-! Convert the scalar mass drive to the sound-speed units used by the
acoustic Cauchy solver, before building the coupled force operator. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem exists_acousticMassDriveOperator {T : ℝ} (hT : 0 < T) {c : SpaceTime → ℝ}
    {v : SpaceTime → Space} {C K : ℝ} (hK : 0 ≤ K)
    (hc : AEStronglyMeasurable c ((timeMeasure T).prod (volume : Measure Space)))
    (hC : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), |c z| ≤ C)
    (A : SlabEnergy T →L[ℝ] Trace T EnergySpace) (hA : ‖A‖ ≤ K)
    (hSolve : ∀ g : SlabEnergy T, ∃ Z : AcousticDriveSolution T hT c v
      (fun z => (g z).fst) (fun z => (g z).snd), Z.energyTrace = A g) :
    ∃ S : SlabEnergy T →L[ℝ] Trace T EnergySpace, ‖S‖ ≤ K*(C^2+1) ∧
      ∀ g : SlabEnergy T, ∃ Z : AcousticDriveSolution T hT c v
        (fun z => c z^2*(g z).fst) (fun z => (g z).snd), Z.energyTrace = S g := by
  obtain ⟨L,hL,hRep⟩ := exists_massToSoundDrive_L2 (T := T) c hc hC
  let S := A.comp L
  refine ⟨S,(opNorm_comp_le A L).trans (mul_le_mul hA hL (norm_nonneg _) hK),?_⟩
  intro g
  obtain ⟨Y,hY⟩ := hSolve (L g)
  have hf : (fun z => (L g z).fst) =ᵐ[(timeMeasure T).prod volume] fun z => c z^2*(g z).fst :=
    (hRep g).mono (fun z hz => congrArg (fun p : AcousticFibre => p.fst) hz)
  have hF : (fun z => (L g z).snd) =ᵐ[(timeMeasure T).prod volume] fun z => (g z).snd := by
    filter_upwards [hRep g] with z hz
    have h := congrArg (fun p : AcousticFibre => p.snd) hz
    change (L g z).snd = (g z).snd at h
    exact h
  exact ⟨Y.congr_rhs hf hF,hY⟩

end ChaplyginBlowup.Acoustic
