import ChaplyginBlowup.LinearEvolutionWeightedSliceBound

/-! Taking a uniform bound of the spatial force slices costs precisely
the duration of the actual forward interval. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace L] {ν : Measure L} [SFinite ν] [IsSeparable ν] {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 3400000 in
theorem normSlice_le_duration_of_relative_propagator
    (B : L → Trace T (E →L[ℝ] E)) (U : ∀ x : L, Evolution T hT (B x))
    (f : L → Trace T E) (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (a : L → ℝ → E)
    (ha : ∀ (x : L) (t : Icc (0:ℝ) T), HasDerivWithinAt (a x)
      (B x t (a x t)+f x t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {K M : ℝ} (hK : 0 ≤ K)
    (hProp : ∀ (x : L) (r : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ K*g t/g r)
    (hInitial : MemLp (fun x => (g s)⁻¹ • a x s) 2 ν)
    (hFinal : AEStronglyMeasurable (fun x => (g t)⁻¹ • a x t) ν) :
    let μ : Measure ℝ := volume.restrict (Icc (s:ℝ) (t:ℝ))
    let F (z : ℝ × L) := ‖traceExtension hT (f z.2) z.1‖/traceExtension hT g z.1
    MemLp F 2 (μ.prod ν) →
    (∀ᵐ r ∂μ, lpNorm (fun x => F (r,x)) 2 ν ≤ M) →
    MemLp (fun x => (g t)⁻¹ • a x t) 2 ν ∧
      lpNorm (fun x => (g t)⁻¹ • a x t) 2 ν ≤ K*(lpNorm (fun x => (g s)⁻¹ • a x s) 2 ν+
        ((t:ℝ)-(s:ℝ))*M) := by
  intro μ F hF hBound
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  obtain ⟨hW,hWBound⟩ :=
    normSlice_le_of_relative_propagator B U f g hg a ha s t hst hK hProp hInitial hFinal hF
  have hμ : μ.real univ = (t:ℝ)-(s:ℝ) := by
    change ((volume.restrict (Icc (s:ℝ) (t:ℝ))) univ).toReal = _
    rw [Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show (s:ℝ) ≤ (t:ℝ) from hst))]
  have hInt : (∫ r, lpNorm (fun x => F (r,x)) 2 ν ∂μ) ≤ ((t:ℝ)-(s:ℝ))*M := by
    calc
      _ ≤ ∫ _ : ℝ, M ∂μ := integral_mono_ae (integrable_lpNorm_l2Slice hF) (integrable_const _) hBound
      _ = _ := by rw [integral_const,smul_eq_mul,hμ]
  exact ⟨hW,hWBound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hInt) hK)⟩

end EulerLinearDuhamel.Evolution
