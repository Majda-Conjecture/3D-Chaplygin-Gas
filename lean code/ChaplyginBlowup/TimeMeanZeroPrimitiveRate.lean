import ChaplyginBlowup.TimeMeanZeroPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuous rate gives the genuine closed-interval derivative of the
zero-mean primitive. Its time average vanishes for every input. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval Topology
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9000000 in
theorem totalTimeIntegral_meanZeroPrimitive {T : ℝ} (hT : 0 < T) (u : TimeL2 T E) :
    totalTimeIntegral hT.le (traceToLp hT.le (meanZeroPrimitive hT.le u)) = 0 := by
  let V := primitiveTrace hT.le u
  let a := T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le V)
  change totalTimeIntegral hT.le
    (traceToLp hT.le (V - ContinuousMap.const (Icc (0:ℝ) T) a)) = 0
  rw [map_sub,map_sub,traceToLp_const_eq_timeConstant,totalTimeIntegral_timeConstant]
  change totalTimeIntegral hT.le (traceToLp hT.le V) -
    T • (T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le V)) = 0
  rw [smul_smul,mul_inv_cancel₀ hT.ne',one_smul,sub_self]

set_option maxHeartbeats 9500000 in
theorem hasDerivWithinAt_meanZeroPrimitive_of_continuousTrace {T : ℝ}
    (hT : 0 ≤ T) (R : Trace T E) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT (meanZeroPrimitive hT (traceToLp hT R)))
      (R t) (Icc 0 T) (t:ℝ) := by
  let r := traceExtension hT R
  let V := primitiveTrace hT (traceToLp hT R)
  let a := T⁻¹ • totalTimeIntegral hT (traceToLp hT V)
  have hr : Continuous r := R.continuous.comp continuous_projIcc
  have hExpr (s : ℝ) (hs : s ∈ Icc 0 T) :
      traceExtension hT (meanZeroPrimitive hT (traceToLp hT R)) s =
        (∫ q in (0:ℝ)..s, r q) - a := by
    change V (projIcc 0 T hT s) - a = _
    rw [projIcc_of_mem hT hs]
    change primitiveTrace hT (traceToLp hT R) ⟨s,hs⟩ - a = _
    rw [primitiveTrace_apply,intervalIntegral_traceToLp_eq]
  have hInt := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ))
    (hr.intervalIntegrable 0 (t:ℝ)) (hr.stronglyMeasurableAtFilter volume (𝓝 (t:ℝ))) hr.continuousAt
  have ht : r t = R t := by
    change R (projIcc 0 T hT t) = R t
    rw [projIcc_of_mem hT t.property]
  rw [ht] at hInt
  exact (hInt.sub_const a).hasDerivWithinAt.congr hExpr (hExpr t t.property)

end ChaplyginBlowup.TimeSobolev
