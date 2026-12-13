import ChaplyginBlowup.ScaledSoundCorrectionLowPhysical
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! Reading an actual lift from its Sobolev time layers does not change
the lift, including its two time derivatives. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5200000 in
theorem scaledSoundCorrectionOfTimeLayers_baseTrace
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (m : ℕ)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 m
      (scaledSoundCorrectionOfTimeLayers hT hf m U hU hUt) = U 0 [] := by
  apply ContinuousMap.ext
  intro t
  exact scaledSoundCorrectionOfTimeLayers_value hT hf m U hU hUt t

set_option maxHeartbeats 5200000 in
theorem scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (m : ℕ)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (H : ScaledSoundCorrectionSpace hT.le hf m)
    (hH : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 m H = U 0 []) :
    scaledSoundCorrectionOfTimeLayers hT.le hf m U hU hUt = H :=
  scaledSlabSobolevBaseTrace_injective hT hf 2 m
    ((scaledSoundCorrectionOfTimeLayers_baseTrace hT.le hf m U hU hUt).trans hH.symm)

end ChaplyginBlowup.Acoustic
