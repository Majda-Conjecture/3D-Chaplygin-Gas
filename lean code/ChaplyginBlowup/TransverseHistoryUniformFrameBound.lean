import ChaplyginBlowup.TransverseHistoryPrescribedMeanBound
import ChaplyginBlowup.TransverseHistoryTraceCoercivity
import ChaplyginBlowup.TransverseHistoryTraceCoefficients
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData

/-! The original frame coercivity supplies a single bound for the
prescribed mean and the normalized forcing, uniform over labels. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 19000000 in
theorem transverseHistory_prescribedMean_bound_of_frameTraces
    {T C Kf L Qmax Amax : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*(T/Real.pi)^2) (hQmax : 0 ≤ Qmax) (hAmax : 0 ≤ Amax)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F)) (A : Trace T (E →L[ℝ] E))
    (hFrame : ∀ t : Icc (0:ℝ) T, Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le Q₁)
      (-((traceExtension hT.le H t).comp (traceExtension hT.le Q t))) t)
    (hV : ∀ t : Icc (0:ℝ) T, ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T) z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hQBound : ‖Q‖ ≤ Qmax) (hABound : ‖A‖ ≤ Amax)
    (hA : ∀ t : Icc (0:ℝ) T,
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t)) :
    let κ := (1-C*(T/Real.pi)^2)/(Kf^2*(1+(T/Real.pi)*L)^2)
    let K := 2*Real.sqrt T*(1+Amax*((T/Real.pi)*Qmax^2/κ))
    let D := 1+K*(Real.sqrt T*Amax)
    0 ≤ K ∧ 0 ≤ D ∧ ∀ (W g : Trace T E) (b : E),
      totalTimeIntegral hT.le (traceToLp hT.le W) = T • b →
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
        ((traceClmApply T A W+g) t) (Icc 0 T) (t:ℝ)) →
      ‖W‖ ≤ D*‖b‖+K*‖traceToLp hT.le g‖ := by
  intro κ K D
  have hPlus : 0 < 1+(T/Real.pi)*L :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (div_nonneg hT.le Real.pi_pos.le) hL))
  have hκ : 0 < κ := div_pos hGap (mul_pos (sq_pos_of_pos hKf) (sq_pos_of_pos hPlus))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨M,hMBound,hM⟩ := exists_timeTraceMultiplier (E := E) (F := F) hT.le
  let U := M Q
  let U₁ := M Q₁
  let G := U.adjoint.comp U
  let J := U.adjoint.comp U₁-U₁.adjoint.comp U
  have hCo (z : TimeL2 T E) (hz : totalTimeIntegral hT.le z = 0) :
      κ*‖z‖^2 ≤ ⟪transverseHistoryOperator hT.le G J z,z⟫ := by
    have hD' (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt (traceExtension hT.le Q) (traceExtension hT.le Q₁ t) t := by
      have ht₀ := Ioo_subset_Icc_self ht
      have he : traceExtension hT.le Q₁ t = Q₁ ⟨t,ht₀⟩ := by
        unfold traceExtension
        rw [projIcc_of_mem hT.le ht₀]
      rw [he]
      exact (hD ⟨t,ht₀⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact transverseHistory_traceCoercivity hT hC hKf hL hGap M hM Q Q₁ V H hFrame hD' hD₁ hV hH hFiber z hz
  let q : ℝ → Trace T (E →L[ℝ] F) := fun _ => Q
  let q₁ : ℝ → Trace T (E →L[ℝ] F) := fun _ => Q₁
  let f : ℝ → Trace T F := fun _ => 0
  obtain ⟨_,_,_,hCoeffs⟩ := transverseHistory_traceCoefficients hT.le (O := univ) (n := 0)
    M hM q q₁ f contDiffOn_const contDiffOn_const contDiffOn_const
  have hU : ‖U‖ ≤ Qmax := (hMBound Q).trans hQBound
  have hGNorm : ‖G‖ ≤ Qmax^2 := by
    change ‖U.adjoint.comp U‖ ≤ Qmax^2
    rw [pow_two]
    have hAdj : ‖U.adjoint‖ = ‖U‖ := ContinuousLinearMap.adjoint.toLinearIsometry.norm_map U
    exact (U.adjoint.opNorm_comp_le U).trans (mul_le_mul (hAdj.trans_le hU) hU (norm_nonneg U) hQmax)
  have hUnit (t : Icc (0:ℝ) T) : IsUnit (gramOperator (Q t)) := by
    apply gramOperator_isUnit (Q t) (inv_pos.mpr hKf)
    intro z
    rw [inv_mul_le_iff₀ hKf]
    exact hFiber t z
  refine ⟨hK,hD₀,fun W g b hMean hRate => ?_⟩
  have h := transverseHistory_closedTrace_norm_le_of_prescribedMean hT hκ Q Q₁ A g W b G J
    (hCoeffs 0).1 (hCoeffs 0).2.1 hUnit hCo hD hA
    (fun t => by simpa only [ContinuousMap.add_apply, traceClmApply_apply] using hRate t) hMean
  let Kloc := 2*Real.sqrt T*(1+‖A‖*((T/Real.pi)*‖G‖/κ))
  have hANonneg : 0 ≤ ‖A‖ :=
    (A (leftEndpoint hT.le)).opNorm_nonneg.trans (A.norm_coe_le_norm (leftEndpoint hT.le))
  have hGK : (T/Real.pi)*‖G‖/κ ≤ (T/Real.pi)*Qmax^2/κ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGNorm (div_nonneg hT.le Real.pi_pos.le)) hκ.le
  have hl : Kloc ≤ K := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*Real.sqrt T)
    exact add_le_add_right (mul_le_mul hABound hGK (by positivity) hAmax) 1
  change ‖W‖ ≤ (1+Kloc*(Real.sqrt T*‖A‖))*‖b‖+Kloc*‖traceToLp hT.le g‖ at h
  have hDcomp : 1+Kloc*(Real.sqrt T*‖A‖) ≤ D :=
    add_le_add_right (mul_le_mul hl (mul_le_mul_of_nonneg_left hABound (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) hANonneg) hK) 1
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hDcomp (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))

end ChaplyginBlowup.Ray
