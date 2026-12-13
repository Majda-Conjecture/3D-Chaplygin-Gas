import ChaplyginBlowup.TimeSobolevCalculus
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A primitive with any prescribed Bochner (L²) derivative. -/

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff ENNReal Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem timeL2_integrable {T : ℝ} (u : TimeL2 T E) :
    Integrable (u : ℝ → E) (timeMeasure T) := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  exact (memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num)))

private theorem timeMeasure_restrict_zero_Ioc {T : ℝ} (t : Icc (0 : ℝ) T) :
    (timeMeasure T).restrict (Ioc 0 t.1) = (volume : Measure ℝ).restrict (Ioc 0 t.1) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl t.2.2)

omit [CompleteSpace E] in
private theorem primitive_setIntegral_eq {T : ℝ} (u : TimeL2 T E) (t : Icc (0 : ℝ) T) :
    ∫ s in Ioc 0 t.1, u s ∂timeMeasure T = ∫ s in 0..t.1, u s := by
  rw [intervalIntegral.integral_of_le t.2.1, timeMeasure_restrict_zero_Ioc t]

/-- Integration from zero as a bounded map into continuous paths on the slab. -/
def primitiveTrace {T : ℝ} (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] Trace T E := by
  let L : TimeL2 T E →ₗ[ℝ] Trace T E :=
    { toFun := fun u =>
        ⟨fun t => ∫ s in Ioc 0 t.1, u s ∂timeMeasure T, by
          have hI : IntervalIntegrable u volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (timeL2_integrable u)
          have hc := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
          rw [uIcc_of_le hT] at hc
          apply (continuousOn_iff_continuous_domRestrict.mp hc).congr
          intro t
          exact (primitive_setIntegral_eq u t).symm⟩
      map_add' := by
        intro u v
        apply ContinuousMap.ext
        intro t
        change (∫ s in Ioc 0 t.1, (u+v) s ∂timeMeasure T) =
          (∫ s in Ioc 0 t.1, u s ∂timeMeasure T) + ∫ s in Ioc 0 t.1, v s ∂timeMeasure T
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))]
        exact integral_add (timeL2_integrable u).restrict (timeL2_integrable v).restrict
      map_smul' := by
        intro c u
        apply ContinuousMap.ext
        intro t
        change (∫ s in Ioc 0 t.1, (c • u) s ∂timeMeasure T) =
           c • ∫ s in Ioc 0 t.1, u s ∂timeMeasure T
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u))]
        exact integral_smul c _ }
  apply L.mkContinuous (Real.sqrt T)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ s in Ioc 0 t.1, u s ∂timeMeasure T‖ ≤ Real.sqrt T * ‖u‖
  rw [primitive_setIntegral_eq]
  exact (norm_intervalIntegral_le le_rfl t.2.1 t.2.2 u).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [t.2.2])) (norm_nonneg _))

theorem primitiveTrace_apply {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T E) (t : Icc (0 : ℝ) T) :
    primitiveTrace hT u t = ∫ s in 0..t.1, u s :=
  primitive_setIntegral_eq u t

/-- A path with zero initial value and its prescribed weak derivative. -/
def primitiveGraph {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T E) : Graph T E :=
  WithLp.toLp 2 (traceToLp hT (primitiveTrace hT u), u)

theorem primitiveGraph_continuous {T : ℝ} (hT : 0 ≤ T) :
    Continuous (primitiveGraph (E := E) hT) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp
    (((traceToLp hT).continuous.comp (primitiveTrace hT).continuous).prodMk continuous_id)

theorem primitiveGraph_mem_H1 {T : ℝ} (hT : 0 < T) (u : TimeL2 T E) :
    primitiveGraph hT.le u ∈ H1 (E := E) T := by
  let S := {v : TimeL2 T E | ∃ g : ℝ → E, (v : ℝ → E) =ᵐ[timeMeasure T] g ∧
     HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hdense : Dense S :=
    Lp.dense_hasCompactSupport_contDiff (μ := timeMeasure T) (p := 2) ENNReal.ofNat_ne_top
  have hclosed : IsClosed {v : TimeL2 T E | primitiveGraph hT.le v ∈ H1 T} :=
    (smoothGraph (E := E) T).range.isClosed_topologicalClosure.preimage (primitiveGraph_continuous hT.le)
  apply closure_minimal _ hclosed (hdense u)
  rintro v ⟨g, hvg, _, hg⟩
  let Z (t : ℝ) := ∫ s in 0..t, g s
  have hZ (t : ℝ) : HasDerivAt Z (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 t)
      (hg.continuous.stronglyMeasurableAtFilter volume _) hg.continuous.continuousAt
  have hd : deriv Z = g := funext fun t => (hZ t).deriv
  have hSmooth : ContDiff ℝ ∞ Z := by
    rw [show (∞ : ℕ∞ω) = (∞ : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv, hd]
    exact ⟨fun t => (hZ t).differentiableAt, by simp, hg⟩
  let path : smoothPaths E := ⟨Z, hSmooth⟩
  have hTrace : primitiveTrace hT.le v = smoothTrace T path := by
    apply ContinuousMap.ext
    intro t
    change (∫ s in Ioc 0 t.1, v s ∂timeMeasure T) = ∫ s in 0..t.1, g s
    rw [integral_congr_ae (ae_restrict_of_ae hvg), intervalIntegral.integral_of_le t.2.1,
      timeMeasure_restrict_zero_Ioc t]
  have hfst := trace_toLp hT (smoothInH1 T path)
  rw [trace_smooth hT] at hfst
  have hsnd : (smoothGraph T path).snd = v := by
    apply Lp.ext
    filter_upwards [smoothGraph_snd_ae T path, hvg] with t hs ht
    change _ = deriv Z t at hs
    rw [hs, hd, ht]
  have heq : primitiveGraph hT.le v = smoothGraph T path := by
    change WithLp.toLp 2 (traceToLp hT.le (primitiveTrace hT.le v), v) = _
    rw [hTrace, hfst, ← hsnd]
    rfl
  rw [Set.mem_ofPred_eq, heq]
  exact Submodule.le_topologicalClosure _ ⟨path, rfl⟩

end ChaplyginBlowup.TimeSobolev
