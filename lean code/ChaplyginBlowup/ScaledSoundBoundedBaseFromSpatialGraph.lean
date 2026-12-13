import ChaplyginBlowup.BoundedSobolevWordLinearReadout
import ChaplyginBlowup.ScaledSpatialWeakWordRead
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! Realize the bounded representative at spatial order two once, then
read it on the actual zeroth time coordinate of the finite sound graph. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

private def constantTraceMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] Trace 0 E := by
  let L : E →ₗ[ℝ] Trace 0 E :=
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  refine L.mkContinuous 1 fun v => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
  intro _
  exact le_rfl

set_option maxHeartbeats 4500000 in
private theorem exists_spatialBoundedSoundBase (freq : ℝ) :
    ∃ B : scaledSpatialJetGraph (K := AcousticFibre) freq 2 →L[ℝ] (Space →ᵇ AcousticFibre),
      ∀ U, (scaledSpatialWordRead freq 2 [] U : Space → AcousticFibre)
        =ᵐ[volume] (B U : Space → AcousticFibre) := by
  let X : Type := scaledSpatialJetGraph (K := AcousticFibre) freq 2
  let R (l : List Space) : X →L[ℝ] Trace 0 EnergySpace :=
    (constantTraceMap EnergySpace).comp (scaledSpatialWordRead freq 2 l)
  have hW (U : X) (t : Icc (0:ℝ) 0) : HasSpatialWeakDerivativesTo 2 (fun w => R w U t) :=
    scaledSpatialWordRead_weak freq 2 U
  obtain ⟨P,hP⟩ := exists_boundedSobolevWordTraceCLM (E := AcousticFibre) (X := X) 2 [] (by simp) R hW
  let t₀ := leftEndpoint (T := (0:ℝ)) le_rfl
  exact ⟨(ContinuousMap.evalCLM ℝ t₀).comp P,fun U => hP U t₀⟩

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 7500000 in
theorem exists_boundedSoundCorrectionBaseTrace_of_spatialReadout
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) (hb : 2 ≤ b) :
    ∃ B : ScaledSoundCorrectionSpace hT hf b →L[ℝ] Trace T (Space →ᵇ AcousticFibre),
      ∀ U t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t : Space → AcousticFibre)
        =ᵐ[volume] (B U t : Space → AcousticFibre) := by
  obtain ⟨B,hB⟩ := exists_spatialBoundedSoundBase freq
  let H (i : Fin 3) : Type := scaledSpatialJetGraph (K := AcousticFibre) freq (b-i.val)
  let P : (∀ i : Fin 3, Trace T (H i)) →L[ℝ] Trace T (H 0) := ContinuousLinearMap.proj 0
  let L : H 0 →L[ℝ] (Space →ᵇ AcousticFibre) := B.comp (lowerScaledSpatialJetGraph hf hb)
  let A := (L.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp
    (P.comp (ScaledSoundCorrectionSpace hT hf b).subtypeL)
  refine ⟨A,?_⟩
  intro U t
  let u : scaledSpatialJetGraph (K := AcousticFibre) freq b := U.1 0 t
  have h := hB (lowerScaledSpatialJetGraph hf hb u)
  rw [scaledSpatialWordRead_lower hf hb [] (by simp),scaledSpatialWordRead_nil] at h
  exact h

end ChaplyginBlowup.Acoustic
