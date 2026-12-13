import ChaplyginBlowup.FiniteL2TimeTrace

/-! The two contributions in the prescribed-mean estimate pass to the
Euclidean trace without a factor depending on the number of words. -/

noncomputable section

open Set
namespace ChaplyginBlowup.TimeSobolev

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4200000 in
theorem norm_finiteL2Trace_le_of_component_prescribedMean_bound
    {T C K : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (a : FiniteL2Array ι E) (u f : ι → Trace T E)
    (h : ∀ i, ‖u i‖ ≤ C*‖a i‖+K*‖traceToLp hT (f i)‖) :
    ‖finiteL2Trace u‖ ≤ C*‖a‖+K*‖traceToLp hT (finiteL2Trace f)‖ := by
  let A : FiniteL2Array ι ℝ := WithLp.toLp 2 fun i => ‖a i‖
  let F : FiniteL2Array ι ℝ := WithLp.toLp 2 fun i => ‖traceToLp hT (f i)‖
  have hA : ‖A‖ = ‖a‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ‖‖a i‖‖ ^ 2 = _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hF : ‖F‖ = ‖traceToLp hT (finiteL2Trace f)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_traceToLp_finiteL2Trace]
    apply Finset.sum_congr rfl
    intro i _
    change ‖‖traceToLp hT (f i)‖‖ ^ 2 = _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hUF : ‖finiteL2Trace u‖ ≤ ‖C • A+K • F‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    change ‖u i t‖ ^ 2 ≤ ‖C*‖a i‖+K*‖traceToLp hT (f i)‖‖ ^ 2
    have hBound : 0 ≤ C*‖a i‖+K*‖traceToLp hT (f i)‖ := by positivity
    rw [Real.norm_of_nonneg hBound]
    exact (sq_le_sq₀ (norm_nonneg _) hBound).mpr (((u i).norm_coe_le_norm t).trans (h i))
  refine hUF.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hC, Real.norm_of_nonneg hK, hA, hF]

end ChaplyginBlowup.TimeSobolev
