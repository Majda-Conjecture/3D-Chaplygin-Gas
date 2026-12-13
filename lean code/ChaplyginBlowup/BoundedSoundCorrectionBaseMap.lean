import ChaplyginBlowup.ScaledSoundBoundedBaseFromSpatialGraph

/-! The bounded representative is a single linear readout of the value
layer of the scaled correction graph. -/

noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def boundedSoundCorrectionBaseMap {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (b : ℕ) (hb : 2 ≤ b) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] Trace T (Space →ᵇ AcousticFibre) :=
  (exists_boundedSoundCorrectionBaseTrace_of_spatialReadout hT hf b hb).choose

theorem boundedSoundCorrectionBaseMap_ae {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (b : ℕ) (hb : 2 ≤ b) (U : ScaledSoundCorrectionSpace hT hf b) (t : Icc (0:ℝ) T) :
    (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t : Space → AcousticFibre) =ᵐ[volume]
      (boundedSoundCorrectionBaseMap hT hf b hb U t : Space → AcousticFibre) :=
  (exists_boundedSoundCorrectionBaseTrace_of_spatialReadout hT hf b hb).choose_spec U t

end ChaplyginBlowup.Acoustic
