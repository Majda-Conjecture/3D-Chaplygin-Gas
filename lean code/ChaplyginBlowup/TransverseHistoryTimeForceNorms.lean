import ChaplyginBlowup.HistoryTimeLabelFubini
import ChaplyginBlowup.TimeSobolevTrace

/-! Pass the historical time norm of the actual force to the two label
norms. Both estimates retain the square root of the historical duration. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Interval
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace V] {ν : Measure V} [SFinite ν]

theorem norm_traceToLp_eq_lpNorm_extension {T : ℝ} (hT : 0 ≤ T) (f : Trace T E) :
    ‖traceToLp hT f‖ = lpNorm (traceExtension hT f) 2 (timeMeasure T) := by
  have h := traceToLp_ae hT f
  have hm := (memLp_congr_ae h).mp (Lp.memLp (traceToLp hT f))
  rw [Lp.norm_def, eLpNorm_congr_ae h, toReal_eLpNorm hm.1]

private theorem timeMeasure_real_univ {T : ℝ} (hT : 0 ≤ T) : (timeMeasure T).real univ = T := by
  change ((timeMeasure T) univ).toReal = T
  rw [show (timeMeasure T) univ = ENNReal.ofReal T by simp [timeMeasure, Real.volume_Ioc],
    ENNReal.toReal_ofReal hT]

set_option maxHeartbeats 3500000 in
theorem memLp_historical_timeForceNorm_l2 [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [IsSeparable ν] {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (f : V → Trace T E)
    (hF : MemLp (fun z : ℝ × V => traceExtension hT (f z.2) z.1) 2 ((timeMeasure T).prod ν))
    (hBound : ∀ᵐ r ∂timeMeasure T, lpNorm (fun x => traceExtension hT (f x) r) 2 ν ≤ M) :
    MemLp (fun x => ‖traceToLp hT (f x)‖) 2 ν ∧
      lpNorm (fun x => ‖traceToLp hT (f x)‖) 2 ν ≤ Real.sqrt T*M := by
  let : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have h := lpNorm_timeSlices_le_of_spatialSlices_le hF hM hBound
  rw [timeMeasure_real_univ hT] at h
  simpa only [norm_traceToLp_eq_lpNorm_extension] using h

set_option maxHeartbeats 4500000 in
theorem memLp_historical_timeForceNorm_essSup {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (f : V → Trace T E) (hMeas : AEStronglyMeasurable (fun x => ‖traceToLp hT (f x)‖) ν)
    (hF : ∀ᵐ z : ℝ × V ∂(timeMeasure T).prod ν, ‖traceExtension hT (f z.2) z.1‖ ≤ M) :
    MemLp (fun x => ‖traceToLp hT (f x)‖) ∞ ν ∧
      lpNorm (fun x => ‖traceToLp hT (f x)‖) ∞ ν ≤ Real.sqrt T*M := by
  let μ := timeMeasure T
  let : IsFiniteMeasure μ := ⟨by simp [μ, timeMeasure, Real.volume_Ioc]⟩
  have hFubini : ∀ᵐ x ∂ν, ∀ᵐ r ∂μ, ‖traceExtension hT (f x) r‖ ≤ M :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hF)
  have hBound : ∀ᵐ x ∂ν, ‖traceToLp hT (f x)‖ ≤ Real.sqrt T*M := by
    filter_upwards [hFubini] with x hx
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
    rw [mul_pow, Real.sq_sqrt hT, timeL2_norm_sq_of_ae hT (traceToLp_ae hT (f x)),
      intervalIntegral.integral_of_le hT]
    have hLp := (memLp_congr_ae (traceToLp_ae hT (f x))).mp (Lp.memLp (traceToLp hT (f x)))
    have hI := (memLp_two_iff_integrable_sq_norm hLp.1).mp hLp
    change (∫ r, ‖traceExtension hT (f x) r‖^2 ∂μ) ≤ T*M^2
    calc
      _ ≤ ∫ _ : ℝ, M^2 ∂μ := integral_mono_ae hI (integrable_const _)
        (hx.mono fun _ hr => (sq_le_sq₀ (norm_nonneg _) hM).mpr hr)
      _ = _ := by rw [integral_const, smul_eq_mul, timeMeasure_real_univ hT]
  have hDom : ∀ᵐ x ∂ν, ‖‖traceToLp hT (f x)‖‖ ≤ Real.sqrt T*M := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hBound
  refine ⟨memLp_top_of_bound hMeas _ hDom, ?_⟩
  rw [← toReal_eLpNorm hMeas, eLpNorm_exponent_top,
    ← ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hM)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hDom)

end ChaplyginBlowup.Ray
