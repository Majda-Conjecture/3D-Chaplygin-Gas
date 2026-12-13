import ChaplyginBlowup.TransverseForcedHistoryProjection
import ChaplyginBlowup.TimeMeanZeroPrimitive
import ChaplyginBlowup.TimeTraceRateProjection

/-! The zero-displacement historical trace has the manuscript's
polynomial zeroth-order bound from its normalized forcing in time (L^2). -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 10000000 in
theorem transverseHistory_L2_norm_le_of_projectedEquation
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E) (F w : TimeL2 T E) (c : E)
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le G J u,u⟫)
    (hw : totalTimeIntegral hT.le w = 0)
    (hEq : transverseHistoryOperator hT.le G J w+timeBackwardIntegral hT.le F =
      timeConstant T c) :
    κ*‖w‖ ≤ (T/Real.pi)*‖F‖ := by
  obtain ⟨w₀,c₀,_,_,hB,hUniq⟩ :=
    exists_transverseForcedHistory_of_projectedCoercivity hT hκ G J F (0:E) hCo
  have he : w = w₀ := hUniq w c (by simpa only [smul_zero] using hw) hEq
  let P := timeMeanZeroProjection (E := E) hT.le
  let I := timeBackwardIntegral (E := E) hT.le
  have hn : κ*‖w‖ ≤ ‖P (I F)‖ := by
    rw [he]
    simpa only [map_zero,sub_zero,add_zero] using hB
  exact hn.trans ((P.comp I).le_of_opNorm_le
    (timeMeanZeroProjection_backwardIntegral_norm_le (E := E) hT) F)

set_option maxHeartbeats 14500000 in
theorem transverseHistory_closedTrace_norm_le_of_normalizedEquation
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E) (A : Trace T (E →L[ℝ] E))
    (g W : Trace T E) (c : E)
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le G J u,u⟫)
    (hMean : totalTimeIntegral hT.le (traceToLp hT.le W) = 0)
    (hEq : transverseHistoryOperator hT.le G J (traceToLp hT.le W)+
      timeBackwardIntegral hT.le (G (traceToLp hT.le g)) = timeConstant T c)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
      (A t (W t)+g t) (Icc 0 T) (t:ℝ)) :
    ‖W‖ ≤ (2*Real.sqrt T*(1+‖A‖*((T/Real.pi)*‖G‖/κ)))*‖traceToLp hT.le g‖ := by
  let w := traceToLp hT.le W
  let f := traceToLp hT.le g
  let K := (T/Real.pi)*‖G‖/κ
  have hTp := div_nonneg hT.le Real.pi_pos.le
  have hL : ‖w‖ ≤ K*‖f‖ := by
    have h := transverseHistory_L2_norm_le_of_projectedEquation hT hκ G J (G f) w c hCo hMean hEq
    have hn : κ*‖w‖ ≤ ((T/Real.pi)*‖G‖)*‖f‖ := by
      exact h.trans ((mul_le_mul_of_nonneg_left (G.le_opNorm f) hTp).trans_eq (mul_assoc _ _ _).symm)
    change ‖w‖ ≤ ((T/Real.pi)*‖G‖/κ)*‖f‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hκ,mul_comm]
    exact hn
  obtain ⟨M,hMN,hM⟩ := exists_timeTraceMultiplier (E := E) (F := E) hT.le
  let r := traceClmApply T A W+g
  have hR : traceToLp hT.le r = M A w+f := by
    change traceToLp hT.le (traceClmApply T A W+g) =
      M A (traceToLp hT.le W)+traceToLp hT.le g
    rw [map_add,traceToLp_traceClmApply_eq hT.le M hM]
  have hW := trace_eq_meanZeroPrimitive_of_hasDerivWithinAt hT W r hRate hMean
  have hAn : 0 ≤ ‖A‖ :=
    (A (leftEndpoint hT.le)).opNorm_nonneg.trans (A.norm_coe_le_norm (leftEndpoint hT.le))
  have hr : ‖M A w+f‖ ≤ (1+‖A‖*K)*‖f‖ := calc
    _ ≤ ‖M A w‖+‖f‖ := norm_add_le _ _
    _ ≤ ‖A‖*‖w‖+‖f‖ := add_le_add ((M A).le_of_opNorm_le (hMN A) w) le_rfl
    _ ≤ ‖A‖*(K*‖f‖)+‖f‖ := add_le_add (mul_le_mul_of_nonneg_left hL hAn) le_rfl
    _ = _ := by ring
  have hV := (meanZeroPrimitive (E := E) hT.le).le_of_opNorm_le
    (meanZeroPrimitive_norm_le hT) (M A w+f)
  rw [hW,hR]
  exact hV.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end ChaplyginBlowup.Ray
