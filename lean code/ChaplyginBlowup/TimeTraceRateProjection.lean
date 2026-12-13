import ChaplyginBlowup.TimeTraceMultiplier
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! Read a pointwise rate product in the original time Hilbert space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 10000000 in
theorem traceToLp_traceClmApply_eq {T : ℝ} (hT : 0 ≤ T)
    (M : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F))
    (hM : ∀ (B : Trace T (E →L[ℝ] F)) (v : TimeL2 T E),
      (M B v : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT B t) (v t))
    (B : Trace T (E →L[ℝ] F)) (V : Trace T E) :
    traceToLp hT (traceClmApply T B V) = M B (traceToLp hT V) := by
  apply Lp.ext
  filter_upwards [traceToLp_ae hT (traceClmApply T B V),hM B (traceToLp hT V),
    traceToLp_ae hT V] with t ht hBt hV
  rw [ht,hBt,hV]
  rfl

end ChaplyginBlowup.TimeSobolev
