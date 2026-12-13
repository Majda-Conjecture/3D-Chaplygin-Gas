import ChaplyginBlowup.ScaledSoundSourcePairCorrectionBound
import ChaplyginBlowup.ScaledSoundCorrectionTimeLayers
import ChaplyginBlowup.NewtonInverseScaledNormTransition
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Convert the same physical linear solution, forcing and background to
the finite-order norms in the first estimate of Lemma 5.5. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 11000000 in
theorem exists_scaledSoundLinearReadout_of_physicalBound
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 1 ≤ freq) {b₀ b j : ℕ} (hb : 1 ≤ b)
    (hLow : b₀ ≤ b) (hbj : b ≤ j)
    (U F F₁ : List Space → Trace T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hF₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (F w)) (F₁ w t) (Icc 0 T) t)
    (Z : Fin 3 → List Space → Trace T EnergySpace)
    (hZ : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => Z i w t))
    (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t) :
    let hp := zero_lt_one.trans_le hf
    let Zj := scaledSoundCorrectionOfTimeLayers hT hp (j+2) Z hZ hZt
    ∀ (u : ScaledSoundCorrectionSpace hT hp j),
    (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT hp 2 j t u = U [] t) →
    ∀ {K D B : ℝ}, 0 ≤ K → 0 ≤ D → 0 ≤ B →
    B ≤ D*(1+‖spatialSobolevTraceSize (Z 0) (j+2)‖+‖spatialSobolevTraceSize (Z 1) (j+1)‖) →
    ‖u‖ ≤ angularFourierFactor*K*(‖spatialSobolevTraceSize F j‖+
      ‖spatialSobolevTraceSize F₁ (j-1)‖+B*‖spatialSobolevTraceSize F b₀‖) →
    let D' := D*(1+2/angularFourierFactor)
    ∃ (Fj : ScaledSoundSourceSpace hT hp j) (Fb : ScaledSoundSourceSpace hT hp b),
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT hp 1 j t Fj = F [] t) ∧
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT hp 1 b t Fb = F [] t) ∧
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT hp 2 j t u = U [] t) ∧
      ‖u‖ ≤ (K*max 2 D'*freq^(j+b+2))*(‖Fj‖+(1+‖Zj‖)*‖Fb‖) := by
  intro hp Zj u hu K D B hK hD hB hBg hBound D'
  have hFmono : ‖spatialSobolevTraceSize F b₀‖ ≤ ‖spatialSobolevTraceSize F b‖ :=
    norm_spatialSobolevTraceSize_monotone F hLow
  have hBound' : ‖u‖ ≤ angularFourierFactor*K*(‖spatialSobolevTraceSize F j‖+
      ‖spatialSobolevTraceSize F₁ (j-1)‖+B*‖spatialSobolevTraceSize F b‖) :=
    hBound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFmono hB))
      (mul_nonneg angularFourierFactor_pos.le hK))
  obtain ⟨Fj,Fb,hFj,hFb,hU⟩ :=
    exists_scaledSoundSources_of_physicalCorrectionBound hT hf hb hbj F F₁ hF hF₁ hFt hK hB hBound'
  have hm : 1 ≤ j+2 := by omega
  let A := freq^(j+2)*‖Zj‖
  have hCaps : ‖spatialSobolevTraceSize (Z 0) (j+2)‖ ≤ A/angularFourierFactor ∧
      ‖spatialSobolevTraceSize (Z 1) (j+2-1)‖ ≤ A/angularFourierFactor :=
    scaledSoundCorrectionOfTimeLayers_physicalBounds hT hf hm Z hZ hZt
  have hCaps₀ : ‖spatialSobolevTraceSize (Z 0) (j+2)‖ ≤ A/angularFourierFactor := hCaps.1
  have hCaps₁ : ‖spatialSobolevTraceSize (Z 1) (j+1)‖ ≤ A/angularFourierFactor := by
    simpa only [show j+2-1 = j+1 by omega] using hCaps.2
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hp.le _) (norm_nonneg _)
  have hA' : 0 ≤ 2/angularFourierFactor := div_nonneg zero_le_two angularFourierFactor_pos.le
  have hD' : 0 ≤ D' := mul_nonneg hD (add_nonneg zero_le_one hA')
  have hBg' : B ≤ D'*(1+A) := calc
    _ ≤ D*(1+A/angularFourierFactor+A/angularFourierFactor) :=
      hBg.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hCaps₀) hCaps₁) hD)
    _ = D*(1+(2/angularFourierFactor)*A) := by ring
    _ ≤ D*((1+2/angularFourierFactor)*(1+A)) := by
      apply mul_le_mul_of_nonneg_left _ hD
      nlinarith only [add_nonneg hA hA']
    _ = _ := by dsimp only [D']; ring
  have hUX : ‖u‖ ≤ K*(2*freq^j*‖Fj‖+D'*(1+A)*(freq^b*‖Fb‖)) :=
    hU.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBg'
      (mul_nonneg (pow_nonneg hp.le _) (norm_nonneg Fb)))) hK)
  refine ⟨Fj,Fb,hFj,hFb,hu,?_⟩
  exact Newton.scaledInverseNorm_le_of_physicalCaps hf hK hD'
    (norm_nonneg Fj) (norm_nonneg Fb) (norm_nonneg Zj) b j hUX

end ChaplyginBlowup.Acoustic
