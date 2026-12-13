import ChaplyginBlowup.TimeMeanZeroPrimitiveRate

/-! The same time primitive can be anchored at the actual activation time,
with its rate valid on the full closed interval. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrate a time rate from the given closed-interval time. -/
def primitiveTraceAt {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) : TimeL2 T E →L[ℝ] Trace T E :=
  let V := primitiveTrace (E := E) hT
  V - (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)).comp ((ContinuousMap.evalCLM ℝ s).comp V)

theorem primitiveTraceAt_at_anchor {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) (v : TimeL2 T E) :
    primitiveTraceAt hT s v s = 0 := sub_self (primitiveTrace hT v s)

set_option maxHeartbeats 2600000 in
theorem trace_eq_const_add_primitiveAt_of_rate {T : ℝ} (hT : 0 ≤ T)
    (s : Icc (0:ℝ) T) (W R : Trace T E)
    (hRate : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT W) (R t) (Icc 0 T) (t:ℝ)) :
    W = ContinuousMap.const (Icc (0:ℝ) T) (W s)+primitiveTraceAt hT s (traceToLp hT R) := by
  let p := primitiveTrace hT (traceToLp hT R)
  have he := trace_eq_const_add_primitive_of_rate hT W R hRate
  have h (t : Icc (0:ℝ) T) : W t = W (leftEndpoint hT)+p t :=
    congrArg (fun v : Trace T E => v t) he
  apply ContinuousMap.ext
  intro t
  change W t = W s+(p t-p s)
  rw [h t,h s]
  abel

set_option maxHeartbeats 2600000 in
theorem hasDerivWithinAt_primitiveTraceAt_of_continuousTrace {T : ℝ} (hT : 0 ≤ T)
    (s t : Icc (0:ℝ) T) (R : Trace T E) :
    HasDerivWithinAt (traceExtension hT (primitiveTraceAt hT s (traceToLp hT R)))
      (R t) (Icc 0 T) (t:ℝ) := by
  let r := traceToLp hT R
  let p := primitiveTrace hT r
  let a := T⁻¹ • totalTimeIntegral hT (traceToLp hT p)
  let w := meanZeroPrimitive hT r
  have he : primitiveTraceAt hT s r = w-ContinuousMap.const (Icc (0:ℝ) T) (w s) := by
    apply ContinuousMap.ext
    intro u
    change p u-p s = (p u-a)-(p s-a)
    abel
  have hd := (hasDerivWithinAt_meanZeroPrimitive_of_continuousTrace hT R t).sub_const (w s)
  have hTrace : traceExtension hT (primitiveTraceAt hT s r) = fun u => traceExtension hT w u-w s := by
    rw [he]
    rfl
  rw [show traceToLp hT R = r from rfl,hTrace]
  exact hd

end ChaplyginBlowup.TimeSobolev
