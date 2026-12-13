import ChaplyginBlowup.ManuscriptFourierNorm
import ChaplyginBlowup.TimeSobolevTrace

/-! The Jacobian factor in (3.63) survives taking the closed-time
supremum or the time L² norm of the same representatives. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

theorem norm_angularFrequencyChange_trace {T : ℝ} (G : Trace T SpatialL2) :
    ‖angularFrequencyChange.compLeftContinuous ℝ (Icc (0:ℝ) T) G‖ =
      angularFourierFactor*‖G‖ := by
  let A := angularFrequencyChange.compLeftContinuous ℝ (Icc (0:ℝ) T) G
  change ‖A‖ = angularFourierFactor*‖G‖
  have hA (t : Icc (0:ℝ) T) : ‖A t‖ = angularFourierFactor*‖G t‖ :=
    norm_angularFrequencyChange (G t)
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (mul_nonneg angularFourierFactor_pos.le (norm_nonneg G))).mpr
    intro t
    rw [hA]
    exact mul_le_mul_of_nonneg_left (G.norm_coe_le_norm t) angularFourierFactor_pos.le
  · have hG : ‖G‖ ≤ ‖A‖/angularFourierFactor := by
      apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg A) angularFourierFactor_pos.le)).mpr
      intro t
      apply (le_div_iff₀ angularFourierFactor_pos).mpr
      rw [mul_comm,← hA]
      exact A.norm_coe_le_norm t
    simpa only [mul_comm] using (le_div_iff₀ angularFourierFactor_pos).mp hG

private theorem norm_timeL2_sq {T : ℝ} (G : TimeL2 T SpatialL2) :
    ‖G‖^2 = ∫ t, ‖G t‖^2 ∂timeMeasure T := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_angularFrequencyChange_timeL2 {T : ℝ} (G : TimeL2 T SpatialL2) :
    ‖angularFrequencyChange.compLpL 2 (timeMeasure T) G‖ = angularFourierFactor*‖G‖ := by
  let A := angularFrequencyChange.compLpL 2 (timeMeasure T) G
  change ‖A‖ = angularFourierFactor*‖G‖
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg angularFourierFactor_pos.le (norm_nonneg _))).mp
  rw [norm_timeL2_sq,mul_pow,norm_timeL2_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [angularFrequencyChange.coeFn_compLpL G] with t ht
  change A t = angularFrequencyChange (G t) at ht
  rw [ht,norm_angularFrequencyChange,mul_pow]

theorem exists_angularWeightedTransform_trace {T s : ℝ} {F : Icc (0:ℝ) T → SpatialL2}
    (G : Trace T SpatialL2) (hG : ∀ t, IsWeightedTransform s (F t) (G t)) :
    ∃ A : Trace T SpatialL2, (∀ t, IsAngularWeightedTransform s 1 (F t) (A t)) ∧
      ‖A‖ = angularFourierFactor*‖G‖ := by
  exact ⟨angularFrequencyChange.compLeftContinuous ℝ (Icc (0:ℝ) T) G,
    fun t => (hG t).isAngularWeightedTransform,norm_angularFrequencyChange_trace G⟩

theorem exists_angularWeightedTransform_timeL2 {T s : ℝ} (F G : TimeL2 T SpatialL2)
    (hG : ∀ᵐ t ∂timeMeasure T, IsWeightedTransform s (F t) (G t)) :
    ∃ A : TimeL2 T SpatialL2, (∀ᵐ t ∂timeMeasure T, IsAngularWeightedTransform s 1 (F t) (A t)) ∧
      ‖A‖ = angularFourierFactor*‖G‖ := by
  let A := angularFrequencyChange.compLpL 2 (timeMeasure T) G
  refine ⟨A,?_,norm_angularFrequencyChange_timeL2 G⟩
  filter_upwards [hG,angularFrequencyChange.coeFn_compLpL G] with t ht he
  change A t = angularFrequencyChange (G t) at he
  rw [he]
  exact ht.isAngularWeightedTransform

end ChaplyginBlowup.Sobolev
