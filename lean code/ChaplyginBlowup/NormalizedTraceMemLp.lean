import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Continuous time traces on compact sets of labels give the joint
integrability required by the actual forward and history slice estimates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.TimeSobolev

variable {V D E : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]

set_option maxHeartbeats 3400000 in
theorem memLp_joint_normalized_traceExtension_of_compact_labels
    {μ : Measure ℝ} {ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T) (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    {K : Set D} (hK : IsCompact K) (label : V → D) (hLabel : Continuous label) (hLabelK : ∀ x, label x ∈ K)
    (W : D → Trace T E) (hW : ContinuousOn W K) :
    MemLp (fun z : ℝ × V => (traceExtension hT q z.1)⁻¹ • traceExtension hT (W (label z.2)) z.1) p
      (μ.prod ν) := by
  let F (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (W (label z.2)) z.1
  let t (z : ℝ × V) := projIcc 0 T hT z.1
  have ht : Continuous t := continuous_projIcc.comp continuous_fst
  have hFamily : Continuous (fun x => W (label x)) := hW.comp_continuous hLabel hLabelK
  have hRead : Continuous (fun z : ℝ × V => W (label z.2) (t z)) :=
    continuous_eval.comp ((hFamily.comp continuous_snd).prodMk ht)
  have hInv : Continuous (fun r : Icc (0:ℝ) T => (q r)⁻¹) := q.continuous.inv₀ fun r => (hq r).ne'
  have hF : Continuous F := (hInv.comp ht).smul hRead
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hInv.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hW
  refine MemLp.of_bound hF.aestronglyMeasurable (max a 0 * max b 0) (Filter.Eventually.of_forall fun z => ?_)
  change ‖(q (t z))⁻¹ • W (label z.2) (t z)‖ ≤ max a 0 * max b 0
  rw [norm_smul]
  exact mul_le_mul ((ha (t z) (mem_univ _)).trans (le_max_left _ _))
    (((W (label z.2)).norm_coe_le_norm (t z)).trans ((hb _ (hLabelK _)).trans (le_max_left _ _)))
    (norm_nonneg _) (le_max_right _ _)

end ChaplyginBlowup.TimeSobolev
