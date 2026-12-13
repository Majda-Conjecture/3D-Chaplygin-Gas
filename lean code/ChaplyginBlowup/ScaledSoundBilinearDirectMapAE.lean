import ChaplyginBlowup.ScaledSoundBilinearDirectMapDef

/-! Specialize the physical bilinear operator to the original scaled
sound correction graph. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 8000000 in
theorem weightedSoundBilinear_ae {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hR : 0 < R) (b : ℕ) (hb : 2 ≤ b)
    (U V : ScaledSoundCorrectionSpace hT hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre)
    (_hu : Continuous u) (hv : ContDiff ℝ ∞ v)
    (hu₀ : (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u)
    (hv₀ : (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v) :
    (weightedSoundBilinear hT hf ha hR b hb U V t : Space → AcousticFibre) =ᵐ[volume]
      weightedSoundBilinearValue a R u v := by
  let X : Type := ScaledSoundCorrectionSpace hT hf b
  let Z : X →L[ℝ] Trace T EnergySpace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
  let D (i : Fin 3) : X →L[ℝ] Trace T EnergySpace :=
    scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 0 [axis i]
  let A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre) := boundedSoundCorrectionBaseMap hT hf b hb
  have hAu : (A U t : Space → AcousticFibre) =ᵐ[volume] u :=
    (boundedSoundCorrectionBaseMap_ae hT hf b hb U t).symm.trans hu₀
  have hDv (i : Fin 3) :
      (D i V t : Space → AcousticFibre) =ᵐ[volume] directional (axis i) v :=
    scaledSlabSobolevAxisTrace_ae_of_smoothBase hT hf 2 b (one_le_two.trans hb) V t v hv hv₀ i
  have hEval : weightedSoundBilinear hT hf ha hR b hb U V t =
      weightedSoundBilinearFromReadouts (X := X) ha hR Z D A U V t := rfl
  have hSlice : weightedSoundBilinearFromReadouts (X := X) ha hR Z D A U V t =
      weightedSoundBilinearSlice ha hR (A U t) (Z V t) (fun i => D i V t) := by
    simp only [weightedSoundBilinearFromReadouts,neg_apply,sum_apply,
      ContinuousMap.neg_apply,ContinuousMap.sum_apply]
    rfl
  let Represents (q : EnergySpace) : Prop :=
    (q : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v
  have hPhysical : Represents (weightedSoundBilinearSlice ha hR (A U t) (Z V t) (fun i => D i V t)) :=
    weightedSoundBilinearSlice_ae ha hR (A U t) (Z V t) (fun i => D i V t) u v hAu hv₀ hDv
  exact Eq.mp (congrArg Represents ((hEval.trans hSlice).symm)) hPhysical

end ChaplyginBlowup.Acoustic
