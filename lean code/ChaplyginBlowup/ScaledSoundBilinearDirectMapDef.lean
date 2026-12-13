import ChaplyginBlowup.BoundedSoundCorrectionBaseMap
import ChaplyginBlowup.ScaledSoundCorrectionAxisTrace
import ChaplyginBlowup.SoundBilinearTraceFromValueReadouts

/-! Specialize the physical bilinear operator to the original scaled
sound correction graph. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def weightedSoundBilinear {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hR : 0 < R) (b : ℕ) (hb : 2 ≤ b) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] ScaledSoundCorrectionSpace hT hf b →L[ℝ]
      Trace T EnergySpace :=
  weightedSoundBilinearFromReadouts (X := ScaledSoundCorrectionSpace hT hf b) ha hR
    (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b)
    (fun i => scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 0 [axis i])
    (boundedSoundCorrectionBaseMap hT hf b hb)

end ChaplyginBlowup.Acoustic
