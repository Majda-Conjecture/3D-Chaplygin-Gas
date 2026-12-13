import ChaplyginBlowup.TimeHilbertContinuous
import ChaplyginBlowup.TimeSobolevCalculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Use continuous forcing in the bounded evolution, with convergence and
uniform bounds in the original time L² space. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

theorem exists_continuousTimeL2_approximation (f : TimeL2 T H) :
    ∃ (u : ℕ → ℝ → H) (hU : ∀ n, ContinuousOn (u n) (Icc 0 T)),
      Tendsto (fun n => continuousTimeL2 (hU n)) atTop (𝓝 f) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖continuousTimeL2 (hU n)‖ ≤ M := by
  let μ := timeMeasure T
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  let _ : μ.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top (by simp [Real.volume_Ioc])
  let L : BoundedContinuousFunction ℝ H →L[ℝ] TimeL2 T H :=
    BoundedContinuousFunction.toLp 2 μ ℝ
  have hL : DenseRange L := BoundedContinuousFunction.toLp_denseRange H μ ℝ (by simp)
  obtain ⟨v,hv,hLim⟩ := mem_closure_iff_seq_limit.1 (hL f)
  choose g hg using hv
  let u (n : ℕ) : ℝ → H := g n
  have hU (n : ℕ) : ContinuousOn (u n) (Icc 0 T) := (g n).continuous.continuousOn
  have hEq (n : ℕ) : continuousTimeL2 (hU n) = v n := by
    rw [← hg n]
    apply Lp.ext
    exact (continuousTimeL2_ae (hU n)).trans
      (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (g n)).symm
  have hBound := (Metric.isBounded_range_of_tendsto v hLim).exists_norm_le
  obtain ⟨M,hM⟩ := hBound
  refine ⟨u,hU,hLim.congr' (Eventually.of_forall fun n => (hEq n).symm),
    max M 0,le_max_right _ _,fun n => ?_⟩
  rw [hEq]
  exact (hM (v n) (mem_range_self n)).trans (le_max_left _ _)

omit [InnerProductSpace ℝ H] in
theorem continuousTimeL2_norm_norm {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T)) :
    ‖continuousTimeL2 hf.norm‖ = ‖continuousTimeL2 hf‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  calc
    _ = eLpNorm (fun t => ‖f t‖) 2 (timeMeasure T) := eLpNorm_congr_ae (continuousTimeL2_ae hf.norm)
    _ = eLpNorm f 2 (timeMeasure T) := eLpNorm_norm _
    _ = _ := eLpNorm_congr_ae (continuousTimeL2_ae hf).symm

omit [InnerProductSpace ℝ H] in
theorem integral_norm_le_continuousTimeL2 {t : ℝ} (ht : t ∈ Icc 0 T)
    {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T)) :
    (∫ s in 0..t, ‖f s‖) ≤ Real.sqrt T * ‖continuousTimeL2 hf‖ := by
  let u := continuousTimeL2 hf.norm
  have hμ : (volume : Measure ℝ).restrict (Ioc 0 t) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl
  have hEq : (∫ s in 0..t, u s) = ∫ s in 0..t, ‖f s‖ := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_mono hμ (continuousTimeL2_ae hf.norm))
  calc
    _ ≤ ‖∫ s in 0..t, ‖f s‖‖ := le_abs_self _
    _ = ‖∫ s in 0..t, u s‖ := congrArg norm hEq.symm
    _ ≤ Real.sqrt (t-0) * ‖u‖ := norm_intervalIntegral_le le_rfl ht.1 ht.2 u
    _ ≤ _ := by
      rw [sub_zero,show ‖u‖ = ‖continuousTimeL2 hf‖ from continuousTimeL2_norm_norm hf]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)

end ChaplyginBlowup.TimeSobolev
