import ChaplyginBlowup.TransverseHistoryZeroOrderTrace
import ChaplyginBlowup.TransverseHistoryProjectionOfNormalizedRate

/-! The zeroth-order historical estimate applies directly to the actual
normalized equation and its zero-displacement endpoint constraint. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 4500000 in
theorem transverseHistory_closedTrace_norm_le_of_normalizedRate
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (A : Trace T (E →L[ℝ] E)) (g W : Trace T E)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hG : ∀ u : TimeL2 T E, (G u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => gramOperator (traceExtension hT.le Q t) (u t))
    (hJ : ∀ u : TimeL2 T E, (J u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => -historySkew (traceExtension hT.le Q t) (traceExtension hT.le Q₁ t) (u t))
    (hUnit : ∀ t, IsUnit (gramOperator (Q t)))
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le G J u,u⟫)
    (hQ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le Q)
      (Q₁ t) (Icc 0 T) (t:ℝ))
    (hA : ∀ t : Icc (0:ℝ) T,
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hW : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
      (A t (W t)+g t) (Icc 0 T) (t:ℝ))
    (hMean : totalTimeIntegral hT.le (traceToLp hT.le W) = 0) :
    ‖W‖ ≤ (2*Real.sqrt T*(1+‖A‖*((T/Real.pi)*‖G‖/κ)))*‖traceToLp hT.le g‖ := by
  obtain ⟨c,hEq⟩ := transverseHistory_projectedEquation_of_normalizedRate (E := E) (F := F)
    hT.le Q Q₁ A g W G J hG hJ hUnit hQ hA hW
  exact transverseHistory_closedTrace_norm_le_of_normalizedEquation (E := E)
    hT hκ G J A g W c hCo hMean hEq hW

end ChaplyginBlowup.Ray
