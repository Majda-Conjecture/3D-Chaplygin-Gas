import ChaplyginBlowup.ScaledSlabSobolevPhysicalNormComparison
import ChaplyginBlowup.ScaledSoundCorrectionFromPhysicalTraces

/-! Read the two physical time layers used in the Newton product estimate
from the same scaled correction. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

/-- Package the same correction at any finite order. -/
def scaledSoundCorrectionOfTimeLayers {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (m : ℕ) (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ScaledSoundCorrectionSpace hT hf m :=
  scaledSlabSobolevOfPhysicalTraces hT hf 2 m U hU (fun i w t _ => hUt i w t)

set_option maxHeartbeats 19000000 in
theorem scaledSoundCorrectionOfTimeLayers_physicalBounds {T freq : ℝ}
    (hT : 0 ≤ T) (hf : 1 ≤ freq) {m : ℕ} (hm : 1 ≤ m)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    let A := freq^m*‖scaledSoundCorrectionOfTimeLayers hT (zero_lt_one.trans_le hf) m U hU hUt‖/angularFourierFactor
    ‖spatialSobolevTraceSize (U 0) m‖ ≤ A ∧ ‖spatialSobolevTraceSize (U 1) (m-1)‖ ≤ A := by
  intro A
  have hi (i : Fin 3) (h : i.val ≤ m) :
      ‖spatialSobolevTraceSize (U i) (m-i.val)‖ ≤ A := by
    refine (le_div_iff₀ angularFourierFactor_pos).mpr ?_
    rw [mul_comm]
    exact norm_physicalTimeLayer_le_scaledSlabSobolevOfPhysicalTraces hT hf 2 m U hU
      (fun i w t _ => hUt i w t) i h
  exact ⟨hi 0 (Nat.zero_le _),hi 1 hm⟩

end ChaplyginBlowup.Acoustic
