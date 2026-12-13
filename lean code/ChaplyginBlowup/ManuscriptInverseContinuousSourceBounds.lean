import ChaplyginBlowup.WeightedInverseContinuousSourceNorm
import ChaplyginBlowup.ManuscriptInverseNorm

/-! Read the high and low spatial inequalities of the same all-order
inverse in the continuous norm of its original exterior force. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 9000000 in
theorem manuscriptWeightedInverse_continuous_source_bounds
    {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P) {b j a₀ dHigh : ℕ} (hj : b+2 ≤ j)
    (Bg : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (U F : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hsrc : ∀ m, HasTimeL2SpatialWeakDerivativesTo m src)
    (hsame : ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre))
    (hB : (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ Ebg ≤ P^a₀) :
    let growth (m : ℕ) := P^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)
    let B (m : ℕ) := manuscriptBackgroundSobolevNorm m Bg Γ Ebg
    let L := ‖spatialSobolevTraceSize F (b+2)‖
    (∀ m, b ≤ m → angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      growth m*(angularFourierFactor*weightedInverseSourceSobolevNorm src m+
        B m*(angularFourierFactor*weightedInverseSourceSobolevNorm src b))) →
    (‖spatialSobolevTraceSize U j‖ ≤ growth j*Real.sqrt T*(‖spatialSobolevTraceSize F j‖+B j*L)) ∧
    (‖spatialSobolevTraceSize U (b+2)‖ ≤
      growth (b+2)*Real.sqrt T*(1+(1+angularFourierFactor*P^a₀))*L) := by
  intro growth B L hU
  have hP₀ : 0 ≤ P := by linarith only [hP]
  have hP₁ : 0 ≤ P^a₀ := pow_nonneg hP₀ _
  have hG (m : ℕ) : 0 ≤ growth m :=
    mul_nonneg (pow_nonneg hP₀ _) (Real.exp_nonneg _)
  have hNorm (m : ℕ) : 0 ≤ B m := by
    unfold B manuscriptBackgroundSobolevNorm
    positivity
  have hFtime (m : ℕ) : weightedInverseSourceSobolevNorm src m ≤ Real.sqrt T*‖spatialSobolevTraceSize F m‖ :=
    weightedInverseSourceSobolevNorm_le_of_same_trace hT.le m src F (hsrc m) (hF m) hsame
  have hSourceLow : weightedInverseSourceSobolevNorm src b ≤ Real.sqrt T*L :=
    (hFtime b).trans (mul_le_mul_of_nonneg_left (norm_spatialSobolevTraceSize_monotone F (by omega))
      (Real.sqrt_nonneg _))
  have hAt (m : ℕ) (hm : b ≤ m) :
      ‖spatialSobolevTraceSize U m‖ ≤ growth m*Real.sqrt T*(‖spatialSobolevTraceSize F m‖+B m*L) := by
    have hRewrite : growth m*(angularFourierFactor*weightedInverseSourceSobolevNorm src m+
        B m*(angularFourierFactor*weightedInverseSourceSobolevNorm src b)) =
        angularFourierFactor*(growth m*(weightedInverseSourceSobolevNorm src m+
          B m*weightedInverseSourceSobolevNorm src b)) := by ring
    have h1 := hU m hm
    rw [hRewrite] at h1
    calc
      _ ≤ growth m*(weightedInverseSourceSobolevNorm src m+B m*weightedInverseSourceSobolevNorm src b) :=
        (mul_le_mul_iff_right₀ angularFourierFactor_pos).mp h1
      _ ≤ growth m*(Real.sqrt T*‖spatialSobolevTraceSize F m‖+B m*(Real.sqrt T*L)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hFtime m) (mul_le_mul_of_nonneg_left hSourceLow (hNorm m))) (hG m)
      _ = _ := by ring
  have hB₁ : weightedInverseBackgroundSobolevNorm (b+2) Bg Γ Ebg ≤ P^a₀ := by
    refine (le_mul_of_one_le_left ?_ ?_).trans hB
    · unfold weightedInverseBackgroundSobolevNorm
      positivity
    · simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.zero_le (b+3))
  have hB₂ : B (b+2) ≤ 1+angularFourierFactor*P^a₀ := by
    change manuscriptBackgroundSobolevNorm (b+2) Bg Γ Ebg ≤ _
    rw [manuscriptBackgroundSobolevNorm_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one |>.trans hB₁)
      angularFourierFactor_pos.le)
  refine ⟨hAt j (by omega), (hAt (b+2) (by omega)).trans ?_⟩
  have hL : 0 ≤ L := norm_nonneg _
  have hG' : 0 ≤ growth (b+2)*Real.sqrt T := mul_nonneg (hG _) (Real.sqrt_nonneg _)
  calc
    _ ≤ growth (b+2)*Real.sqrt T*(L+(1+angularFourierFactor*P^a₀)*L) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB₂ hL)) hG'
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
