import ChaplyginBlowup.ScaledSoundCorrectionFromPhysicalTraces
import ChaplyginBlowup.ScaledSpatialJetUnitFrequencyNorm
import ChaplyginBlowup.ScaledSpatialJetFrequencyComparison

/-! A physical estimate at the three actual time levels gives the
manuscript correction norm and retains the same physical initial value. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 16000000 in
theorem exists_scaledSoundCorrection_of_unscaledTimeBudget {T freq : ℝ}
    (hT : 0 ≤ T) (hf : 1 ≤ freq) (j : ℕ)
    (U V W : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t))
    (hUV : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U w)) (V w t) (Icc 0 T) t)
    (hVW : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (V w)) (W w t) (Icc 0 T) t)
    {B : ℝ} (hB : 0 ≤ B)
    (h₀ : ‖spatialSobolevTraceSize U j‖ ≤ B)
    (h₁ : ‖spatialSobolevTraceSize V (j-1)‖ ≤ B)
    (h₂ : ‖spatialSobolevTraceSize W (j-2)‖ ≤ B) :
    ∃ H : ScaledSoundCorrectionSpace hT (zero_lt_one.trans_le hf) j,
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT (zero_lt_one.trans_le hf) 2 j t H = U [] t) ∧
      scaledSlabSoundInitial hT (zero_lt_one.trans_le hf) j H = acousticScalarL2 (U [] (leftEndpoint hT)) ∧
      ‖H‖ ≤ angularFourierFactor*B := by
  let hp := zero_lt_one.trans_le hf
  obtain ⟨H,hValue,hInit,hNorm⟩ :=
    exists_scaledSoundCorrection_of_physicalTraces hT hp j U V W hU hV hW hUV hVW
  have hAB : 0 ≤ angularFourierFactor*B := mul_nonneg angularFourierFactor_pos.le hB
  have hScaled (m : ℕ) (Z : List Space → Trace T EnergySpace)
      (hZ : ∀ t, HasSpatialWeakDerivativesTo m (fun w => Z w t))
      (h : ‖spatialSobolevTraceSize Z m‖ ≤ B) :
      ‖scaledSpatialJetTraceOfWeakWords hp Z hZ‖ ≤ angularFourierFactor*B := by
    refine (scaledSpatialJetTraceOfWeakWords_compare_one hf Z hZ).1.trans ?_
    rw [norm_scaledSpatialJetTraceOfWeakWords_one]
    exact mul_le_mul_of_nonneg_left h angularFourierFactor_pos.le
  have hF₁ : angularFourierFactor*B ≤ freq*(angularFourierFactor*B) :=
    le_mul_of_one_le_left hAB hf
  have hF₂ : angularFourierFactor*B ≤ freq^2*(angularFourierFactor*B) := by
    refine le_mul_of_one_le_left hAB ?_
    simpa only [pow_zero] using pow_le_pow_right₀ hf (Nat.zero_le 2)
  exact ⟨H,hValue,hInit,(hNorm _ hAB).mpr
    ⟨hScaled j U (hU j) h₀,(hScaled (j-1) V (hV (j-1)) h₁).trans hF₁,
      (hScaled (j-2) W (hW (j-2)) h₂).trans hF₂⟩⟩

end ChaplyginBlowup.Acoustic
