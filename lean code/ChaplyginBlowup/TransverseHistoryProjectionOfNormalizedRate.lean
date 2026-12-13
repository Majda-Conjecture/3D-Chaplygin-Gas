import ChaplyginBlowup.TransverseHistoryProjectedFromTraceRate
import ChaplyginBlowup.TransverseHistoryGramRateOfNormalizedTrace
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! Every admissible closed normalized history satisfies the same
projected Gram/skew equation. This also applies to its parameter derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem traceToLp_product_eq_of_action
    {T : ℝ} (hT : 0 ≤ T) (V : TimeL2 T E →L[ℝ] TimeL2 T E)
    (B : Trace T (E →L[ℝ] E)) (w : Trace T E)
    (hV : ∀ u : TimeL2 T E,
      (V u : ℝ → E) =ᵐ[timeMeasure T] fun t => traceExtension hT B t (u t)) :
    V (traceToLp hT w) = traceToLp hT (traceClmApply T B w) := by
  apply Lp.ext
  filter_upwards [hV (traceToLp hT w),traceToLp_ae hT w,
    traceToLp_ae hT (traceClmApply T B w)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

set_option maxHeartbeats 15000000 in
theorem transverseHistory_projectedEquation_of_normalizedRate
    {T : ℝ} (hT : 0 ≤ T)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (A : Trace T (E →L[ℝ] E)) (g W : Trace T E)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hG : ∀ u : TimeL2 T E, (G u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => gramOperator (traceExtension hT Q t) (u t))
    (hJ : ∀ u : TimeL2 T E, (J u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => -historySkew (traceExtension hT Q t) (traceExtension hT Q₁ t) (u t))
    (hUnit : ∀ t, IsUnit (gramOperator (Q t)))
    (hQ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT Q)
      (Q₁ t) (Icc 0 T) (t:ℝ))
    (hA : ∀ t : Icc (0:ℝ) T,
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hW : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W)
      (A t (W t)+g t) (Icc 0 T) (t:ℝ)) :
    ∃ c : E, transverseHistoryOperator hT G J (traceToLp hT W)+
      timeBackwardIntegral hT (G (traceToLp hT g)) = timeConstant T c := by
  have hQadj : Continuous (fun t => (Q t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp Q.continuous
  have hQ₁adj : Continuous (fun t => (Q₁ t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp Q₁.continuous
  let M : Trace T (E →L[ℝ] E) := ⟨fun t => gramOperator (Q t),hQadj.clm_comp Q.continuous⟩
  let S : Trace T (E →L[ℝ] E) :=
    ⟨fun t => -historySkew (Q t) (Q₁ t),
      ((hQ₁adj.clm_comp Q.continuous).sub (hQadj.clm_comp Q₁.continuous)).neg⟩
  let P := traceClmApply T M W
  let D := traceClmApply T M g-traceClmApply T S W
  let w := traceToLp hT W
  let r := traceToLp hT g
  have hP : G w = traceToLp hT P := traceToLp_product_eq_of_action hT G M W hG
  have hD : G r-J w = traceToLp hT D := by
    change G r-J w = traceToLp hT (traceClmApply T M g-traceClmApply T S W)
    rw [map_sub,← traceToLp_product_eq_of_action hT G M g hG,
      ← traceToLp_product_eq_of_action hT J S W hJ]
  have hRate (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT P)
      (D t) (Icc 0 T) (t:ℝ) := by
    have h := transverseHistory_gramRate_of_normalizedTrace hT Q Q₁ A g W t
      (hUnit t) (hQ t) (hA t) (hW t)
    change HasDerivWithinAt (fun s => gramOperator (traceExtension hT Q s) (traceExtension hT W s))
      (gramOperator (Q t) (g t)-(-historySkew (Q t) (Q₁ t) (W t))) (Icc 0 T) (t:ℝ)
    rw [sub_neg_eq_add]
    exact h
  exact ⟨_,transverseHistory_projectedEquation_of_gramTraceRate hT G J w (G r) P D hP hD hRate⟩

end ChaplyginBlowup.Ray
