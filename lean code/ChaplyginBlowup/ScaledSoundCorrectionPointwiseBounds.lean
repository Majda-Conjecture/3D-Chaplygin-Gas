import ChaplyginBlowup.PhysicalSobolevCoordinateSupremum
import ChaplyginBlowup.ScaledSoundCorrectionLowPhysical
import ChaplyginBlowup.SobolevCoordinateRepresentativeIdentity

/-! The pointwise spatial derivatives of the weighted strong time
layers use the same E graph and the fixed q+4 frequency loss. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 12000000 in
theorem exists_scaledSoundCorrection_pointwiseWeightedBounds :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) {q b : ℕ}, q+4 ≤ b →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace)
        (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
        (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
        (u : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i t, Continuous (u i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume] u i t) →
      ∀ i (w : List (Fin 3)), w.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        ‖orderedDerivative (w.map axis) (u i t) x‖ ≤
          C*(freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖) := by
  obtain ⟨D,hD,hBound⟩ := exists_norm_coordinateRepresentative_le_spatialSobolevTraceSize (E := AcousticFibre)
  refine ⟨D/angularFourierFactor,div_pos hD angularFourierFactor_pos,?_⟩
  intro T freq hT hf q b hqb U hU hUt u hu hu₀ i w hw t x
  obtain ⟨B,hB,_⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U i) (hU i)
  have hSame : u i t = (B [] t : Space → AcousticFibre) :=
    Measure.eq_of_ae_eq ((hu₀ i t).symm.trans (hB [] t)) (hu i t) (B [] t).continuous
  have hDerivative : orderedDerivative (w.map axis) (u i t) = (B (w.map axis) t : Space → AcousticFibre) := by
    rw [hSame]
    exact orderedDerivative_eq_sobolevCoordinateRepresentative (fun l => U i l t) (fun n => hU i n t)
      (fun l => B l t) (fun l => hB l t) w
  rw [hDerivative]
  refine (hBound q (U i) (hU i (q+2)) w hw t (B (w.map axis) t)
    (B (w.map axis) t).continuous (hB (w.map axis) t) x).trans ?_
  have hPhysical := norm_scaledSoundCorrectionOfTimeLayers_lowPhysical hT hf hqb U hU hUt i
  have hTerm : ‖spatialSobolevTraceSize (U i) (q+2)‖ ≤
      (freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖)/angularFourierFactor :=
    (le_div_iff₀ angularFourierFactor_pos).mpr ((mul_comm _ _).trans_le hPhysical)
  exact (mul_le_mul_of_nonneg_left hTerm hD.le).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
