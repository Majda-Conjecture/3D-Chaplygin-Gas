import ChaplyginBlowup.NewtonCarlemanOrderNorm
import ChaplyginBlowup.ScaledSoundCoherentPhysicalTimeLayers

/-! Finite Carleman norm gives all ordinary time layers of the same
correction. No regularity of any other spatial representative is needed. -/

noncomputable section

open Set
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 15500000 in
theorem exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm
    {T freq radius : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (u : ScaledSoundCorrectionSpace hT.le hf b) :
    let L (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] ScaledSoundCorrectionSpace hT.le hf b :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    carlemanOrderNorm radius freq L u ≠ ⊤ →
    ∃ W : Fin 3 → List Space → Trace T EnergySpace,
      W 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u ∧
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => W i w t)) ∧
      ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (W i.castSucc w)) (W i.succ w t) (Icc 0 T) t := by
  intro L hFinite
  let X : Type := ScaledSoundCorrectionSpace hT.le hf b
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hf (b+m)
  obtain ⟨V,hV⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top (E := X) (H := H) hf L u hFinite
  let base : Trace T EnergySpace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u
  have hBase (m : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) (V m) = base := by
    have h := scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hf 2
      (Nat.le_add_right b m) (V m)
    change scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b (L m (V m)) = _ at h
    rw [hV m] at h
    exact h.symm
  obtain ⟨W,hW,hWeak,hTime,_⟩ :=
    exists_allOrderTimeLayers_of_scaledSlabSobolevLifts (E := AcousticFibre) hT hf 2 b base V hBase
  exact ⟨W,hW,hWeak,hTime⟩

end ChaplyginBlowup.Acoustic
