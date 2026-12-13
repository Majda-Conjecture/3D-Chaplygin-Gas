import ChaplyginBlowup.LinearEvolutionWeightedForcingIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Prod

/-! The essential supremum on labels and angles follows by applying the
relative Duhamel estimate to the same trajectories at almost every label. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace L] {ν : Measure L} [SFinite ν] {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 4600000 in
theorem essSupSlice_le_of_relative_propagator
    (B : L → Trace T (E →L[ℝ] E)) (U : ∀ x : L, Evolution T hT (B x))
    (f : L → Trace T E) (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (a : L → ℝ → E)
    (ha : ∀ (x : L) (t : Icc (0:ℝ) T), HasDerivWithinAt (a x)
      (B x t (a x t)+f x t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hProp : ∀ (x : L) (r : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ K*g t/g r)
    (hInitial : MemLp (fun x => (g s)⁻¹ • a x s) ∞ ν)
    (hFinal : AEStronglyMeasurable (fun x => (g t)⁻¹ • a x t) ν)
    (hSource : ∀ᵐ z : ℝ × L ∂(volume.restrict (Icc (s:ℝ) (t:ℝ))).prod ν,
      ‖traceExtension hT (f z.2) z.1‖/traceExtension hT g z.1 ≤ M) :
    MemLp (fun x => (g t)⁻¹ • a x t) ∞ ν ∧
      lpNorm (fun x => (g t)⁻¹ • a x t) ∞ ν ≤ K*(lpNorm (fun x => (g s)⁻¹ • a x s) ∞ ν+
        ((t:ℝ)-(s:ℝ))*M) := by
  let μ : Measure ℝ := volume.restrict (Icc (s:ℝ) (t:ℝ))
  let A (x : L) := (g s)⁻¹ • a x s
  let W (x : L) := (g t)⁻¹ • a x t
  let D := K*(lpNorm A ∞ ν+((t:ℝ)-(s:ℝ))*M)
  have hst₀ : (s:ℝ) ≤ (t:ℝ) := hst
  have hD : 0 ≤ D := mul_nonneg hK
    (add_nonneg lpNorm_nonneg (mul_nonneg (sub_nonneg.mpr hst₀) hM))
  let F (r : ℝ) (x : L) := ‖traceExtension hT (f x) r‖/traceExtension hT g r
  have hF (x : L) : Continuous (fun r => F r x) :=
    (((f x).continuous.comp continuous_projIcc).norm).div
      (g.continuous.comp continuous_projIcc) (fun r => (hg (projIcc 0 T hT r)).ne')
  have hS : ∀ᵐ x ∂ν, ∀ᵐ r ∂μ, F r x ≤ M :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hSource)
  have hPoint : ∀ᵐ x ∂ν, ‖W x‖ ≤ D := by
    filter_upwards [hS,ae_le_lpNorm_exponent_top hInitial] with x hx hA
    have hIntegral : (∫ r in (s:ℝ)..(t:ℝ), F r x) ≤ ((t:ℝ)-(s:ℝ))*M := by
      calc
        _ ≤ ∫ _ : ℝ in (s:ℝ)..(t:ℝ), M := intervalIntegral.integral_mono_ae_restrict hst₀
          ((hF x).intervalIntegrable _ _) intervalIntegrable_const hx
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
    have h := (U x).path_div_weight_le_integral_of_relative_propagator
      (f x) g hg (a x) (ha x) s t hst (hProp x)
    have hSNorm : ‖a x s‖/g s = ‖A x‖ := by
      change _ = ‖(g s)⁻¹ • a x s‖
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hg s).le),inv_mul_eq_div]
    change ‖(g t)⁻¹ • a x t‖ ≤ D
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hg t).le),inv_mul_eq_div]
    rw [hSNorm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hA hIntegral) hK)
  refine ⟨memLp_top_of_bound hFinal D hPoint,?_⟩
  change lpNorm W ∞ ν ≤ D
  rw [← toReal_eLpNorm hFinal,eLpNorm_exponent_top,← ENNReal.toReal_ofReal hD]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hPoint)

end EulerLinearDuhamel.Evolution
