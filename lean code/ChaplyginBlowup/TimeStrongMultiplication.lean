import ChaplyginBlowup.HilbertL2StrongLimit
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.TimeSobolevSpace

/-! Strong limits of genuine time-dependent bounded operator actions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

theorem memLp_top_of_timeContinuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) : MemLp f ∞ (timeMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

set_option maxHeartbeats 2100000 in
theorem exists_timeL2_limit_of_bounded_operator_action
    (A : ℕ → ℝ → H →L[ℝ] H) (hA : ∀ n, MemLp (A n) ∞ (timeMeasure T))
    {D : ℝ} (hB : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ D)
    (B : ℝ → H →L[ℝ] H)
    (hLim : ∀ᵐ t ∂timeMeasure T, ∀ z : H, Tendsto (fun n => A n t z) atTop (𝓝 (B t z)))
    (u : TimeL2 T H) :
    ∃ v : TimeL2 T H, (v : ℝ → H) =ᵐ[timeMeasure T] (fun t => B t (u t)) ∧
      Tendsto (fun n => boundedL2Multiplier (hA n) u) atTop (𝓝 v) := by
  let M (t : ℝ) := D * ‖u t‖
  have hM : MemLp M 2 (timeMeasure T) := (Lp.memLp u).norm.const_mul D
  refine exists_hilbertL2_limit_of_dominated (fun n => boundedL2Multiplier (hA n) u) hM ?_ ?_
  · intro n
    filter_upwards [boundedL2Multiplier_ae (hA n) u,hB n] with t ht hb
    rw [ht]
    exact ((A n t).le_opNorm (u t)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · filter_upwards [hLim,ae_all_iff.mpr (fun n => boundedL2Multiplier_ae (hA n) u)] with t ht hK
    exact (ht (u t)).congr' (Eventually.of_forall fun n => (hK n).symm)

end ChaplyginBlowup.TimeSobolev
