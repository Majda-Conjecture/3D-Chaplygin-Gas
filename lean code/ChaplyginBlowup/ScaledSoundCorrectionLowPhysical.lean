import ChaplyginBlowup.ScaledSoundCorrectionTimeLayers
import ChaplyginBlowup.ScaledSlabSobolevCoherentRestrictions
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Read the fixed low physical norms from the same correction at high
order, paying only the frequency exponent of the requested order. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 6500000 in
theorem scaledSoundCorrectionOfTimeLayers_value {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (m : ℕ) (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) :
    scaledSlabSobolevValue (K := AcousticFibre) hT hf 2 m t
      (scaledSoundCorrectionOfTimeLayers hT hf m U hU hUt) = U 0 [] t :=
  scaledSlabSobolevValue_ofPhysicalTraces hT hf 2 m U hU (fun i w s _ => hUt i w s) t

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 6000000 in
theorem norm_scaledSoundCorrectionOfTimeLayers_lowPhysical {T freq : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) {q b : ℕ} (hqb : q+4 ≤ b)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (i : Fin 3) :
    let hp := zero_lt_one.trans_le hf
    angularFourierFactor*‖spatialSobolevTraceSize (U i) (q+2)‖ ≤
      freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le hp b U hU hUt‖ := by
  intro hp
  let m := q+4
  let A := scaledSoundCorrectionOfTimeLayers hT.le hp b U hU hUt
  let B := scaledSoundCorrectionOfTimeLayers hT.le hp m U hU hUt
  let L := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 hqb
  have hSlice (t : Icc (0:ℝ) T) :
      scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 2 m t (L A) =
        scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 2 m t B :=
    (scaledSlabSobolevValue_lower hT.le hp 2 hqb A t).trans
      ((scaledSoundCorrectionOfTimeLayers_value hT.le hp b U hU hUt t).trans
        (scaledSoundCorrectionOfTimeLayers_value hT.le hp m U hU hUt t).symm)
  have hEq : L A = B := scaledSlabSobolevValue_injective hT hp 2 m (L A) B hSlice
  have hNorm : ‖B‖ ≤ ‖A‖ := hEq ▸ norm_lowerScaledSlabSobolevGraph_le hT.le hp 2 hqb A
  have hi : i.val ≤ 2 := by omega
  have hmono : q+2 ≤ m-i.val := by dsimp only [m]; omega
  have hi' : i.val ≤ m := by dsimp only [m]; omega
  have hPhys : angularFourierFactor*‖spatialSobolevTraceSize (U i) (m-i.val)‖ ≤ freq^m*‖B‖ :=
    norm_physicalTimeLayer_le_scaledSlabSobolevOfPhysicalTraces hT.le hf 2 m U hU
      (fun i w t _ => hUt i w t) i hi'
  exact (mul_le_mul_of_nonneg_left (norm_spatialSobolevTraceSize_monotone (U i) hmono)
    angularFourierFactor_pos.le).trans (hPhys.trans (mul_le_mul_of_nonneg_left hNorm (pow_nonneg hp.le _)))

end ChaplyginBlowup.Acoustic
