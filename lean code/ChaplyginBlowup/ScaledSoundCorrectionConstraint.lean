import ChaplyginBlowup.ScaledSlabSobolevCoherentRestrictions
import ChaplyginBlowup.SoundEnergyReflection

/-! On the actual weighted correction space, both the reflection and the
zero initial sound condition are kernels of continuous linear maps. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
/-- The time-zero coordinate of the normalized derivative graph as a
continuous trace of the same weighted physical field. -/
def scaledSoundCorrectionBaseTrace {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] Trace T EnergySpace := by
  let I := Icc (0:ℝ) T
  let H (i : Fin 3) : Type := scaledSpatialJetGraph (K := AcousticFibre) freq (b-i.val)
  let j : SpatialJetIndex b := ⟨0,Fin.elim0⟩
  let P : H 0 →L[ℝ] EnergySpace :=
    (spatialJetRead freq b j).comp (scaledSpatialJetGraph (K := AcousticFibre) freq b).subtypeL
  let Q : (∀ i : Fin 3, Trace T (H i)) →L[ℝ] Trace T (H 0) := ContinuousLinearMap.proj 0
  exact (P.compLeftContinuous ℝ I).comp (Q.comp (ScaledSoundCorrectionSpace hT hf b).subtypeL)

set_option maxHeartbeats 3200000 in
theorem scaledSoundCorrectionBaseTrace_value {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (b : ℕ) (U : ScaledSoundCorrectionSpace hT hf b) (t : Icc (0:ℝ) T) :
    scaledSoundCorrectionBaseTrace hT hf b U t =
      scaledSlabSobolevValue (K := AcousticFibre) hT hf 2 b t U := rfl

set_option synthInstance.maxHeartbeats 450000 in
def scaledSoundCorrectionConstraint {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] (Trace T EnergySpace × HilbertSpatialL2 ℝ) :=
  let W := scaledSoundCorrectionBaseTrace hT hf b
  (W-(soundTraceReflection T).comp W).prod (scaledSlabSoundInitial hT hf b)

set_option maxHeartbeats 4200000 in
theorem scaledSoundCorrectionConstraint_eq_zero_iff {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (b : ℕ) (U : ScaledSoundCorrectionSpace hT hf b) :
    scaledSoundCorrectionConstraint hT hf b U = 0 ↔
      scaledSoundCorrectionBaseTrace hT hf b U =
        soundTraceReflection T (scaledSoundCorrectionBaseTrace hT hf b U) ∧
      scaledSlabSoundInitial hT hf b U = 0 := by
  let W := scaledSoundCorrectionBaseTrace hT hf b U
  let S := scaledSlabSoundInitial hT hf b U
  change (W-soundTraceReflection T W,S) = (0,0) ↔
    W = soundTraceReflection T W ∧ S = 0
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),congrArg Prod.snd h⟩
  · rintro ⟨hW,hS⟩
    rw [sub_eq_zero.mpr hW,hS]

end ChaplyginBlowup.Acoustic
