import ChaplyginBlowup.TransverseForcedHistoryCoercivity
import ChaplyginBlowup.TransverseForcedHistoryNormalizedDerivative
import ChaplyginBlowup.TimeProjectedMomentum
import ChaplyginBlowup.PhysicalMassProjection

/-! Solve the forced historical transverse equation on the fixed
mean-zero space and read its actual closed-interval amplitude. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational ChaplyginBlowup.Acoustic

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 14500000 in
theorem exists_transverseForcedHistory_of_frame
    {T K Kf L : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-K*(T/Real.pi)^2)
    (Q Q₁ Q₂ : ℝ → E →L[ℝ] F)
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q₁ t) t)
    (hQ₁d : ∀ t ∈ Icc 0 T, HasDerivAt Q₁ (Q₂ t) t)
    (hQ₂ : ContinuousOn Q₂ (Icc 0 T))
    (hFibre : ∀ t ∈ Icc 0 T, ∀ y : E, ‖y‖ ≤ Kf*‖Q t y‖)
    (U U₁ U₂ : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hU : ∀ y : TimeL2 T E, (U y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q t (y t))
    (hU₁ : ∀ y : TimeL2 T E, (U₁ y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q₁ t (y t))
    (hU₂ : ∀ y : TimeL2 T E, (U₂ y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q₂ t (y t))
    (A H : TimeL2 T F →L[ℝ] TimeL2 T F)
    (hFrame₁ : U₁ = A.comp U) (hFrame₂ : U₂ = -(H.comp U))
    (hA : ‖A‖ ≤ L) (hH : ∀ x : TimeL2 T F, ⟪H x,x⟫ ≤ K*‖x‖^2)
    (hLow : ∀ y : TimeL2 T E, ‖y‖ ≤ Kf*‖U y‖)
    (f : Trace T F) (w₀ : E) :
    let κ := (1-K*(T/Real.pi)^2)/(Kf^2*(1+(T/Real.pi)*L)^2)
    let B := transverseHistoryOperator hT.le (U.adjoint.comp U) (U.adjoint.comp U₁-U₁.adjoint.comp U)
    let I := timeBackwardIntegral (E := E) hT.le
    let P := timeMeanZeroProjection (E := E) hT.le
    let g := U.adjoint (traceToLp hT.le f)
    let c := timeConstant T w₀
    ∃ W : Trace T E, totalTimeIntegral hT.le (traceToLp hT.le W) = T • w₀ ∧
      κ*‖traceToLp hT.le W-c‖ ≤ ‖P (I g+B c)‖ ∧
      ∀ t : Icc (0:ℝ) T,
        let N := Ring.inverse (gramOperator (Q t))
        HasDerivWithinAt (traceExtension hT.le W)
          (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t)))) (Icc 0 T) t := by
  intro κ B I P g c
  have hQ : ContinuousOn Q (Icc 0 T) := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
  have hQ₁ : ContinuousOn Q₁ (Icc 0 T) := fun t ht => (hQ₁d t ht).continuousAt.continuousWithinAt
  have hTπ : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  have hPlus : 0 < 1+(T/Real.pi)*L := by linarith only [mul_nonneg hTπ hL]
  have hκ : 0 < κ := div_pos hGap (mul_pos (sq_pos_of_pos hKf) (sq_pos_of_pos hPlus))
  let G := U.adjoint.comp U
  let J := U.adjoint.comp U₁-U₁.adjoint.comp U
  have hCo (y : TimeL2 T E) (hy : totalTimeIntegral hT.le y = 0) : κ*‖y‖^2 ≤ ⟪B y,y⟫ :=
    transverseHistoryOperator_coercive_of_frame hT hK hKf hL hGap Q Q₁ Q₂ hQ hQ₁ hQ₂
      (fun s hs => hQd s (Ioo_subset_Icc_self hs)) (fun s hs => hQ₁d s (Ioo_subset_Icc_self hs))
      U U₁ U₂ hU hU₁ hU₂ A H hFrame₁ hFrame₂ hA hH hLow y hy
  obtain ⟨w,C,hw,hwEq,hwNorm,_⟩ :=
    exists_transverseForcedHistory_of_projectedCoercivity hT hκ G J g w₀ hCo
  have hUnit (t : Icc (0:ℝ) T) : IsUnit (gramOperator (Q t)) := by
    apply gramOperator_isUnit (Q t) (inv_pos.mpr hKf)
    intro y
    rw [inv_mul_le_iff₀ hKf]
    exact hFibre t t.property y
  let M : Trace T (E →L[ℝ] E) :=
    ⟨fun t => gramOperator (Q t), (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hQ).clm_comp hQ
      |>.domRestrict⟩
  let N : Trace T (E →L[ℝ] E) :=
    ⟨fun t => Ring.inverse (gramOperator (Q t)),
      continuousOn_iff_continuous_domRestrict.mp (fun t ht =>
        (gramInverse_hasDerivAt (hQd t ht) (hUnit ⟨t,ht⟩)).continuousAt.continuousWithinAt)⟩
  have hNM (t : Icc (0:ℝ) T) (y : E) : N t (M t y) = y := by
    exact congrArg (fun X : E →L[ℝ] E => X y) (Ring.inverse_mul_cancel _ (hUnit t))
  have hMN (t : Icc (0:ℝ) T) (y : E) : M t (N t y) = y := by
    exact congrArg (fun X : E →L[ℝ] E => X y) (Ring.mul_inverse_cancel _ (hUnit t))
  have hG : (G w : ℝ → E) =ᵐ[timeMeasure T] fun s => (traceExtension hT.le M s) (w s) := by
    filter_upwards [timeOperator_action_adjoint_ae Q hQ U hU (U w), hU w, ae_timeInterior T]
      with s hAdj hBase hs
    rw [show G w s = U.adjoint (U w) s from rfl,hAdj,hBase]
    change (Q s).adjoint (Q s (w s)) = gramOperator (Q (projIcc 0 T hT.le s)) (w s)
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]
    rfl
  obtain ⟨W,hW,hGram⟩ := exists_transverseForcedHistory_continuous_of_projection
    hT.le G J M N hNM hMN g w C hG hwEq
  have hWL : w = traceToLp hT.le W := Lp.ext (hW.trans (traceToLp_ae hT.le W).symm)
  refine ⟨W,hWL ▸ hw,hWL ▸ hwNorm,?_⟩
  let R : Trace T E := ⟨fun t => (Q t).adjoint (f t),
    (ContinuousLinearMap.adjoint.continuous.comp hQ.domRestrict).clm_apply f.continuous⟩
  have hg : g = traceToLp hT.le R := by
    apply Lp.ext
    filter_upwards [timeOperator_action_adjoint_ae Q hQ U hU (traceToLp hT.le f),
      traceToLp_ae hT.le f, traceToLp_ae hT.le R, ae_timeInterior T] with s hs hFS hRS htime
    change U.adjoint (traceToLp hT.le f) s = traceToLp hT.le R s
    rw [hs,hFS,hRS]
    change (Q s).adjoint (f (projIcc 0 T hT.le s)) =
      (Q (projIcc 0 T hT.le s)).adjoint (f (projIcc 0 T hT.le s))
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self htime)]
  let S : Trace T (E →L[ℝ] E) :=
    ⟨fun t => (Q t).adjoint.comp (Q₁ t)-(Q₁ t).adjoint.comp (Q t),
      (((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hQ).clm_comp hQ₁).sub
        ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hQ₁).clm_comp hQ)).domRestrict⟩
  have hJ : (J w : ℝ → E) =ᵐ[timeMeasure T] fun s => (traceExtension hT.le S s) (w s) := by
    filter_upwards [Lp.coeFn_sub (U.adjoint (U₁ w)) (U₁.adjoint (U w)),
      timeOperator_action_adjoint_ae Q hQ U hU (U₁ w),
      timeOperator_action_adjoint_ae Q₁ hQ₁ U₁ hU₁ (U w),
      hU w, hU₁ w, ae_timeInterior T] with s hs hAdj hAdj₁ hBase hBase₁ htime
    change (U.adjoint (U₁ w)-U₁.adjoint (U w)) s = _
    rw [hs]
    change U.adjoint (U₁ w) s-U₁.adjoint (U w) s = _
    rw [hAdj,hAdj₁,hBase,hBase₁]
    change _ = S (projIcc 0 T hT.le s) (w s)
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self htime)]
    rfl
  intro t
  have hGramDeriv := transverseForcedHistory_gramDerivative hT.le g w J M S R W C hg hW hJ hGram t
  have hRate : R t-S t (W t) = (Q t).adjoint (f t)+historySkew (Q t) (Q₁ t) (W t) := by
    change (Q t).adjoint (f t)-
      ((Q t).adjoint.comp (Q₁ t)-(Q₁ t).adjoint.comp (Q t)) (W t) = _
    simp only [historySkew,sub_apply,comp_apply]
    abel
  rw [hRate] at hGramDeriv
  exact transverseForcedHistory_normalizedDerivative hT.le Q Q₁ (fun t => hQd t t.property)
    hUnit W ((Q t).adjoint (f t)) t hGramDeriv

end ChaplyginBlowup.Ray
