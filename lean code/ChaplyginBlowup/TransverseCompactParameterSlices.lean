import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The compact lifted chart gives a finite real supremum of the actual
closed-slab slice norms at each order. This supplies finiteness for the
quantitative induction without assuming any derivative-growth bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.TimeSobolev

variable {D E V : Type*} [TopologicalSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 4300000 in
theorem exists_uniform_normalized_trace_slice_bound {ν : Measure V} [IsFiniteMeasure ν] (p : ℝ≥0∞)
    {T : ℝ} (q : Trace T ℝ) (hq : ∀ t, 0 < q t) {L : Set D} (hL : IsCompact L)
    (label : V → D) (hLabel : Continuous label) (hLabelL : ∀ x, label x ∈ L)
    (W : D → Trace T E) (hW : ContinuousOn W L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Icc (0:ℝ) T,
      MemLp (fun z => (q t)⁻¹ • W (label z) t) p ν ∧
      lpNorm (fun z => (q t)⁻¹ • W (label z) t) p ν ≤ C := by
  have hInv : Continuous (fun t : Icc (0:ℝ) T => (q t)⁻¹) := q.continuous.inv₀ (fun t => (hq t).ne')
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hInv.continuousOn
  obtain ⟨c, hc⟩ := hL.exists_bound_of_continuousOn hW
  let M := max b 0*max c 0
  refine ⟨lpNorm (fun _ : V => M) p ν, lpNorm_nonneg, fun t => ?_⟩
  have hS : Continuous (fun z => (q t)⁻¹ • W (label z) t) :=
    continuous_const.smul ((continuous_eval_const t).comp (hW.comp_continuous hLabel hLabelL))
  have hBound (z : V) : ‖(q t)⁻¹ • W (label z) t‖ ≤ M := by
    rw [norm_smul]
    exact mul_le_mul ((hb t (mem_univ t)).trans (le_max_left _ _))
      (((W (label z)).norm_coe_le_norm t).trans ((hc _ (hLabelL z)).trans (le_max_left _ _)))
      (norm_nonneg _) (le_max_right _ _)
  exact ⟨MemLp.of_bound hS.aestronglyMeasurable M (Eventually.of_forall hBound),
    lpNorm_mono_real (memLp_const M) hBound⟩

end ChaplyginBlowup.TimeSobolev
