import ChaplyginBlowup.TransverseHistoryNormalizedTraceBound

/-! Subtract the prescribed historical mean from the same trace. The shifted
force contains the original force and the coefficient acting on that mean. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 6600000 in
theorem transverseHistory_closedTrace_norm_le_of_prescribedMean
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (A : Trace T (E →L[ℝ] E)) (g W : Trace T E) (a : E)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hG : ∀ u : TimeL2 T E, (G u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => gramOperator (traceExtension hT.le Q t) (u t))
    (hJ : ∀ u : TimeL2 T E, (J u : ℝ → E) =ᵐ[timeMeasure T]
      fun t => -historySkew (traceExtension hT.le Q t) (traceExtension hT.le Q₁ t) (u t))
    (hUnit : ∀ t, IsUnit (gramOperator (Q t)))
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le G J u,u⟫)
    (hQ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hA : ∀ t : Icc (0:ℝ) T,
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hW : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
      (A t (W t)+g t) (Icc 0 T) (t:ℝ))
    (hMean : totalTimeIntegral hT.le (traceToLp hT.le W) = T • a) :
    let K := 2*Real.sqrt T*(1+‖A‖*((T/Real.pi)*‖G‖/κ))
    ‖W‖ ≤ (1+K*(Real.sqrt T*‖A‖))*‖a‖+K*‖traceToLp hT.le g‖ := by
  intro K
  let C : Trace T E := ContinuousMap.const (Icc (0:ℝ) T) a
  let V := W-C
  let f := g+traceClmApply T A C
  have hMeanV : totalTimeIntegral hT.le (traceToLp hT.le V) = 0 := by
    change totalTimeIntegral hT.le (traceToLp hT.le (W-ContinuousMap.const _ a)) = 0
    rw [map_sub, map_sub, traceToLp_const_eq_timeConstant, totalTimeIntegral_timeConstant, hMean, sub_self]
  have hRateV (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT.le V)
      (A t (V t)+f t) (Icc 0 T) (t:ℝ) := by
    have h := (hW t).sub_const a
    have hEval : A t (V t)+f t = A t (W t)+g t := by
      change A t ((W-C) t)+(g+traceClmApply T A C) t = _
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, traceClmApply_apply, map_sub]
      abel
    rw [hEval]
    exact h
  have hV : ‖V‖ ≤ K*‖traceToLp hT.le f‖ :=
    transverseHistory_closedTrace_norm_le_of_normalizedRate hT hκ Q Q₁ A f V G J hG hJ hUnit hCo hQ hA hRateV hMeanV
  have hC : ‖C‖ ≤ ‖a‖ := (ContinuousMap.norm_le C (norm_nonneg a)).mpr fun _ => le_rfl
  have hPos : 0 ≤ ‖A‖ :=
    (A (leftEndpoint hT.le)).opNorm_nonneg.trans (A.norm_coe_le_norm (leftEndpoint hT.le))
  have hProd : ‖traceClmApply T A C‖ ≤ ‖A‖*‖a‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hPos (norm_nonneg a))).mpr
    intro t
    rw [traceClmApply_apply]
    exact ((A t).le_opNorm a).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg a))
  have hOp : ‖traceToLp (E := E) hT.le‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hF : ‖traceToLp hT.le f‖ ≤ ‖traceToLp hT.le g‖+(Real.sqrt T*‖A‖)*‖a‖ := by
    change ‖traceToLp hT.le (g+traceClmApply T A C)‖ ≤ _
    rw [map_add, mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (((traceToLp hT.le).le_of_opNorm_le hOp _).trans (mul_le_mul_of_nonneg_left hProd (Real.sqrt_nonneg _))))
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  calc
    ‖W‖ = ‖V+C‖ := by simp [V]
    _ ≤ ‖V‖+‖C‖ := norm_add_le _ _
    _ ≤ K*(‖traceToLp hT.le g‖+(Real.sqrt T*‖A‖)*‖a‖)+‖a‖ :=
      add_le_add (hV.trans (mul_le_mul_of_nonneg_left hF hK)) hC
    _ = _ := by ring

end ChaplyginBlowup.Ray
