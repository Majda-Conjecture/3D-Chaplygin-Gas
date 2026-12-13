import ChaplyginBlowup.TransverseForcedHistoryProjection
import ChaplyginBlowup.TimeMeanZeroPrimitive

/-! Integrating the actual Gram-rate trace recovers the projected history
equation on the same time Hilbert-space representatives. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem transverseHistory_projectedEquation_of_gramTraceRate
    {T : ℝ} (hT : 0 ≤ T)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E) (w F : TimeL2 T E) (P D : Trace T E)
    (hP : G w = traceToLp hT P) (hD : F-J w = traceToLp hT D)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT P)
      (D t) (Icc 0 T) (t:ℝ)) :
    transverseHistoryOperator hT G J w+timeBackwardIntegral hT F =
      timeConstant T (P (leftEndpoint hT)+totalTimeIntegral hT (F-J w)) := by
  let d := F-J w
  let a := P (leftEndpoint hT)
  let I := timeBackwardIntegral (E := E) hT
  have hEq := trace_eq_const_add_primitive_of_rate hT P D hRate
  have hRead := congrArg (traceToLp hT) hEq
  change traceToLp hT P = traceToLp hT
    (ContinuousMap.const (Icc (0:ℝ) T) a+primitiveTrace hT (traceToLp hT D)) at hRead
  rw [map_add,traceToLp_const_eq_timeConstant,← hP,← hD] at hRead
  have hRead₀ : G w = timeConstant T a+timeForwardIntegral hT d := hRead
  change G w-I (J w)+I F = timeConstant T (a+totalTimeIntegral hT d)
  have he : G w-I (J w)+I F = G w+I d := by
    change G w-I (J w)+I F = G w+I (F-J w)
    rw [map_sub]
    abel
  rw [he,hRead₀]
  change timeConstant T a+timeForwardIntegral hT d+
    (timeConstant T (totalTimeIntegral hT d)-timeForwardIntegral hT d) =
      timeConstant T (a+totalTimeIntegral hT d)
  rw [map_add]
  abel

end ChaplyginBlowup.Ray
