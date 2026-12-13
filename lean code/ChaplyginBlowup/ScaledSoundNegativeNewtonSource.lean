import ChaplyginBlowup.ScaledSoundSourceNewtonReadout

/-! The negative physical residual has the same finite source budget as
the Fourier-normalized residual in the Newton iteration. -/

noncomputable section

open Set
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev Newton

private theorem orderReadoutNorm_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]
    (P : ∀ m, H m →L[ℝ] E) (f : E) (m : ℕ) :
    orderReadoutNorm P (-f) m = orderReadoutNorm P f m := by
  apply le_antisymm
  · apply le_iInf
    intro y
    have h : P m (-y.val) = -f := by rw [map_neg,y.property]
    exact (iInf_le _ ⟨-y.val,h⟩).trans_eq (congrArg ENNReal.ofReal (norm_neg y.val))
  · apply le_iInf
    intro y
    have h : P m (-y.val) = f := by rw [map_neg,y.property,neg_neg]
    exact (iInf_le _ ⟨-y.val,h⟩).trans_eq (congrArg ENNReal.ofReal (norm_neg y.val))

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 10500000 in
theorem exists_negativeSoundSourceTimeLayers_of_finiteNewtonReadout
    {T freq radius : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (f : Trace T EnergySpace) :
    let Q (m : ℕ) : ScaledSoundSourceSpace hT.le hf (b+m) →L[ℝ] Trace T EnergySpace :=
      scaledSoundSourceNewtonReadout hT.le hf (b+m)
    carlemanOrderNorm radius freq Q (angularFourierFactor • f) ≠ ⊤ →
    ∃ F F₁ : List Space → Trace T EnergySpace,
      F [] = -f ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t)) ∧
      ∀ w (t : Icc (0:ℝ) T),
        HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t := by
  intro Q hFinite
  let H (m : ℕ) : Type := ScaledSoundSourceSpace hT.le hf (b+m)
  let P (m : ℕ) : H m →L[ℝ] Trace T EnergySpace :=
    scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+m)
  have hPhysical : carlemanOrderNorm radius freq P f ≠ ⊤ := by
    rw [← carlemanOrderNorm_scaledSoundSourceNewtonReadout hT.le hf b f]
    exact hFinite
  have hNegative : carlemanOrderNorm radius freq P (-f) ≠ ⊤ := by
    change carlemanNorm radius freq (orderReadoutNorm P (-f)) ≠ ⊤
    rw [funext (orderReadoutNorm_neg P f)]
    exact hPhysical
  exact exists_allOrderSourceTimeLayers_of_finiteCarlemanNorm hT hf b (-f) hNegative

end ChaplyginBlowup.Acoustic
