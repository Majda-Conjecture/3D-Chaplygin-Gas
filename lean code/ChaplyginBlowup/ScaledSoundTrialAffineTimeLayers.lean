import ChaplyginBlowup.ScaledSoundCoherentPhysicalTimeLayers
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout

/-! The prepared profile and a correction with coherent lifts give
the time layers of their actual sum, including both closed endpoints. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 15500000 in
theorem exists_scaledSoundTrial_timeLayers_of_lifts
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (base z : ScaledSoundCorrectionSpace hT.le hf b) :
    (∀ m, ∃ v : ScaledSoundCorrectionSpace hT.le hf (b+m),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) v = base) →
    (∀ m, ∃ w : ScaledSoundCorrectionSpace hT.le hf (b+m),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) w = z) →
    ∃ (U : Fin 3 → List Space → Trace T EnergySpace)
      (hU : ∀ i m t, HasSpatialWeakDerivativesTo m (fun l => U i l t))
      (hUt : ∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t),
      U 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b (base+z) ∧
        scaledSoundCorrectionOfTimeLayers hT.le hf b U hU hUt = base+z := by
  classical
  intro hBase hCorr
  choose V hV using hBase
  choose W hW using hCorr
  let Y (m : ℕ) : scaledSlabSobolevGraph AcousticFibre hT.le hf 2 (b+m) := V m+W m
  let L (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
  let J : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace :=
    scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
  have hTrace (m : ℕ) :
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) (Y m) = J (base+z) := by
    have h₁ : L m (Y m) = base+z :=
      (map_add (L m) (V m) (W m)).trans (congrArg₂ (·+·) (hV m) (hW m))
    calc
      _ = J (L m (Y m)) :=
        (scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) (Y m)).symm
      _ = _ := congrArg (fun x : ScaledSoundCorrectionSpace hT.le hf b => J x) h₁
  let data := @exists_allOrderTimeLayers_of_scaledSlabSobolevLifts AcousticFibre _ _ _
    T freq hT hf 2 b (J (base+z)) Y hTrace
  obtain ⟨U,hU₀,hU,hUt,_⟩ := data
  have heq := @scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace T freq hT hf b U hU hUt
    (base+z) hU₀.symm
  exact ⟨U,hU,hUt,hU₀,heq⟩

end ChaplyginBlowup.Acoustic
