import ChaplyginBlowup.TimeOperatorH1Bounds

/-! Moving coefficients vary in the same time Hilbert space through
bounded linear multiplication by their continuous time traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 10000000 in
theorem exists_timeTraceMultiplier {T : ℝ} (hT : 0 ≤ T) :
    ∃ L : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F),
      (∀ A : Trace T (E →L[ℝ] F), ‖L A‖ ≤ ‖A‖) ∧
        ∀ (A : Trace T (E →L[ℝ] F)) (u : TimeL2 T E),
          (L A u : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT A t) (u t) := by
  classical
  have hLift (A : Trace T (E →L[ℝ] F)) :=
    exists_timeOperator_action (T := T) (traceExtension hT A)
      (A.continuous.comp continuous_projIcc).continuousOn
  choose M hM using hLift
  let N : Trace T (E →L[ℝ] F) →ₗ[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F) :=
    { toFun := M
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [hM (A+B) u,hM A u,hM B u,Lp.coeFn_add (M A u) (M B u)]
          with t hs ha hb hAdd
        change M (A+B) u t = (M A u+M B u) t
        rw [hs,hAdd]
        change (traceExtension hT A t+traceExtension hT B t) (u t) = M A u t+M B u t
        rw [add_apply,ha,hb]
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [hM (a • A) u,hM A u,Lp.coeFn_smul a (M A u)] with t hs ha hSmul
        change M (a • A) u t = (a • M A u) t
        rw [hs,hSmul]
        change (a • traceExtension hT A t) (u t) = a • M A u t
        rw [smul_apply,ha] }
  have hN (A : Trace T (E →L[ℝ] F)) : ‖N A‖ ≤ 1*‖A‖ := by
    rw [one_mul]
    change ‖M A‖ ≤ ‖A‖
    have hA (t : ℝ) (_ht : t ∈ Icc 0 T) : ‖traceExtension hT A t‖ ≤ ‖A‖ :=
      A.norm_coe_le_norm (projIcc 0 T hT t)
    have hA₀ : 0 ≤ ‖A‖ :=
      (A (leftEndpoint hT)).opNorm_nonneg.trans (A.norm_coe_le_norm (leftEndpoint hT))
    exact (M A).opNorm_le_bound hA₀ fun u =>
      timeOperator_norm_le (traceExtension hT A) hA u (M A u) (hM A u)
  have hContinuous := AddMonoidHomClass.continuous_of_bound N (1:ℝ) hN
  let L : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F) :=
    { toLinearMap := N, cont := hContinuous }
  refine ⟨L,?_,?_⟩
  · intro A
    change ‖N A‖ ≤ ‖A‖
    have h := hN A
    rw [one_mul] at h
    exact h
  · intro A u
    change (M A u : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT A t) (u t)
    exact hM A u

end ChaplyginBlowup.TimeSobolev
