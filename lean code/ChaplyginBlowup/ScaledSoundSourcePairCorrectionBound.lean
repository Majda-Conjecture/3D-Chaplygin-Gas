import ChaplyginBlowup.ScaledSoundSourcePhysicalBudget

/-! Scale the two norms of the original exterior force while preserving
their force and derivative representatives at both orders. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 36000000 in
theorem exists_scaledSoundSources_of_physicalCorrectionBound
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 1 ≤ freq) {b j : ℕ} (hb : 1 ≤ b) (hbj : b ≤ j)
    (F F₁ : List Space → Trace T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hF₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (F w)) (F₁ w t) (Icc 0 T) t)
    {correction K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hCorrection : correction ≤ angularFourierFactor*K*(‖spatialSobolevTraceSize F j‖+
      ‖spatialSobolevTraceSize F₁ (j-1)‖+B*‖spatialSobolevTraceSize F b‖)) :
    ∃ (Fhigh : ScaledSoundSourceSpace hT (zero_lt_one.trans_le hf) j)
      (Flow : ScaledSoundSourceSpace hT (zero_lt_one.trans_le hf) b),
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT (zero_lt_one.trans_le hf) 1 j t Fhigh = F [] t) ∧
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT (zero_lt_one.trans_le hf) 1 b t Flow = F [] t) ∧
      correction ≤ K*(2*freq^j*‖Fhigh‖+B*(freq^b*‖Flow‖)) := by
  obtain ⟨Fhigh,hHigh,hFhigh,hF₁high⟩ :=
    exists_scaledSoundSource_physicalBudgets hT hf (hb.trans hbj) F F₁ hF hF₁ hFt
  obtain ⟨Flow,hLow,hFlow,_⟩ :=
    exists_scaledSoundSource_physicalBudgets hT hf hb F F₁ hF hF₁ hFt
  refine ⟨Fhigh,Flow,hHigh,hLow,hCorrection.trans ?_⟩
  calc
    _ = K*(angularFourierFactor*‖spatialSobolevTraceSize F j‖+
        angularFourierFactor*‖spatialSobolevTraceSize F₁ (j-1)‖+
        B*(angularFourierFactor*‖spatialSobolevTraceSize F b‖)) := by ring
    _ ≤ K*(freq^j*‖Fhigh‖+freq^j*‖Fhigh‖+B*(freq^b*‖Flow‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFhigh hF₁high)
        (mul_le_mul_of_nonneg_left hFlow hB)) hK
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
