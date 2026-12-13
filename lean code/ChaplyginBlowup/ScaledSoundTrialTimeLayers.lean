import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout
import ChaplyginBlowup.ScaledSlabSobolevRestrictionInjectivity

/-! Every order of the trial's strong time layers restricts to the
original trial. The shared base trace determines the correction graph. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8500000 in
theorem lowerScaledSoundCorrectionOfTimeLayers_eq_of_baseTrace {T freq : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (b m : ℕ) (u : ScaledSoundCorrectionSpace hT.le hf b)
    (Z : Fin 3 → List Space → Trace T EnergySpace)
    (hZ : ∀ i j t, HasSpatialWeakDerivativesTo j (fun w => Z i w t))
    (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t)
    (hBase : Z 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u) :
    lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
      (scaledSoundCorrectionOfTimeLayers hT.le hf (b+m) Z hZ hZt) = u := by
  let W := scaledSoundCorrectionOfTimeLayers hT.le hf (b+m) Z hZ hZt
  have hTrace := scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) W
  have hTraceW := scaledSoundCorrectionOfTimeLayers_baseTrace hT.le hf (b+m) Z hZ hZt
  exact scaledSlabSobolevBaseTrace_injective (E := AcousticFibre) hT hf 2 b (hTrace.trans (hTraceW.trans hBase))

end ChaplyginBlowup.Acoustic
