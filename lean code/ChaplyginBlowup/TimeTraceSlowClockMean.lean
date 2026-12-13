import ChaplyginBlowup.TimeZeroEndpoint

/-! The prescribed leading coordinate is an average in slow time.
The physical trace is evaluated at the same rescaled time before the
separate packet-amplitude multiplier is attached. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem totalTimeIntegral_traceToLp_eq_intervalIntegral {T : ℝ}
    (hT : 0 ≤ T) (W : Trace T E) :
    totalTimeIntegral hT (traceToLp hT W) = ∫ t in 0..T, traceExtension hT W t := by
  rw [totalTimeIntegral_apply,intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
  exact integral_congr_ae (traceToLp_ae hT W)

set_option maxHeartbeats 6800000 in
theorem totalTimeIntegral_traceToLp_rescale {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ)
    (W : Trace T E) (Wslow : Trace (μ*T) E)
    (hRead : ∀ t : Icc (0:ℝ) T, W t = Wslow ⟨μ*t,mul_nonneg hμ.le t.property.1,
      mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩) :
    totalTimeIntegral hT (traceToLp hT W) =
      μ⁻¹ • totalTimeIntegral (mul_nonneg hμ.le hT) (traceToLp (mul_nonneg hμ.le hT) Wslow) := by
  let hS := mul_nonneg hμ.le hT
  rw [totalTimeIntegral_traceToLp_eq_intervalIntegral,totalTimeIntegral_traceToLp_eq_intervalIntegral]
  have hSame : (∫ t in 0..T, traceExtension hT W t) =
      ∫ t in 0..T, traceExtension hS Wslow (μ*t) := by
    rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hμt : μ*t ∈ Icc 0 (μ*T) :=
      ⟨mul_nonneg hμ.le htI.1,mul_le_mul_of_nonneg_left htI.2 hμ.le⟩
    rw [traceExtension,projIcc_of_mem hT htI,traceExtension,projIcc_of_mem hS hμt]
    exact hRead ⟨t,htI⟩
  rw [hSame,intervalIntegral.integral_comp_mul_left _ hμ.ne',mul_zero]

theorem leadingHistory_rescale_prescribedMean {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (W : Trace T E) (Wslow : Trace (μ*T) E) (ξT : E)
    (hRead : ∀ t : Icc (0:ℝ) T, W t = Wslow ⟨μ*t,mul_nonneg hμ.le t.property.1,
      mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩)
    (hEnd : totalTimeIntegral (mul_nonneg hμ.le hT.le)
      (traceToLp (mul_nonneg hμ.le hT.le) Wslow) = ξT) :
    totalTimeIntegral hT.le (traceToLp hT.le W) = T • ((μ*T)⁻¹ • ξT) := by
  rw [totalTimeIntegral_traceToLp_rescale hT.le hμ W Wslow hRead,hEnd,smul_smul]
  have hScale : μ⁻¹ = T*(μ*T)⁻¹ := by field_simp [hμ.ne',hT.ne']
  rw [hScale]

end ChaplyginBlowup.TimeSobolev
