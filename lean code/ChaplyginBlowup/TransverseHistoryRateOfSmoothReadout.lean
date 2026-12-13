import ChaplyginBlowup.TransverseHistoryNormalizedClosedTrace
import ChaplyginBlowup.TransverseForcedHistoryGramDerivative

/-! The smooth continuous representative keeps the exact normalized
physical forcing and frame-rate term on the full closed history. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 11500000 in
theorem transverseHistory_rate_of_smoothReadout
    {T : ℝ} (hT : 0 ≤ T) (Q Q₁ : Trace T (E →L[ℝ] F))
    (f : Trace T F) (W : Trace T E) (w g : TimeL2 T E)
    (J : TimeL2 T E →L[ℝ] TimeL2 T E) (c : E)
    (hQ : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hUnit : ∀ t, IsUnit (gramOperator (Q t)))
    (hw : traceToLp hT W = w)
    (hg : (g : ℝ → E) =ᵐ[timeMeasure T] fun t =>
      (traceExtension hT Q t).adjoint (traceExtension hT f t))
    (hJ : (J w : ℝ → E) =ᵐ[timeMeasure T] fun t =>
      -historySkew (traceExtension hT Q t) (traceExtension hT Q₁ t) (w t))
    (hGram : ∀ t : Icc (0:ℝ) T, gramOperator (Q t) (W t) =
      c-totalTimeIntegral hT (g-J w)+primitiveTrace hT (g-J w) t) :
    ∀ t : Icc (0:ℝ) T, let N := Ring.inverse (gramOperator (Q t))
      HasDerivWithinAt (traceExtension hT W)
        (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t))))
        (Icc 0 T) (t:ℝ) := by
  have hQc : Continuous (fun t => (Q t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp Q.continuous
  have hQ₁c : Continuous (fun t => (Q₁ t).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp Q₁.continuous
  let p : Trace T E := ⟨fun t => (Q t).adjoint (f t), hQc.clm_apply f.continuous⟩
  let G : Trace T (E →L[ℝ] E) := ⟨fun t => gramOperator (Q t),hQc.clm_comp Q.continuous⟩
  let S : Trace T (E →L[ℝ] E) :=
    ⟨fun t => (Q t).adjoint.comp (Q₁ t)-(Q₁ t).adjoint.comp (Q t),
      (hQc.clm_comp Q₁.continuous).sub (hQ₁c.clm_comp Q.continuous)⟩
  have hp : g = traceToLp hT p := Lp.ext (hg.trans (traceToLp_ae hT p).symm)
  have hw₀ : (w : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT W := hw ▸ traceToLp_ae hT W
  have hS (t : Icc (0:ℝ) T) (z : E) : -(S t z) = historySkew (Q t) (Q₁ t) z := by
    change -(((Q t).adjoint.comp (Q₁ t)-(Q₁ t).adjoint.comp (Q t)) z) = _
    simp only [historySkew,sub_apply,comp_apply]
    abel
  have hJS : (J w : ℝ → E) =ᵐ[timeMeasure T] fun t => (traceExtension hT S t) (w t) := by
    filter_upwards [hJ] with t ht
    rw [ht]
    change -historySkew (Q (projIcc 0 T hT t)) (Q₁ (projIcc 0 T hT t)) (w t) =
      S (projIcc 0 T hT t) (w t)
    rw [← hS,neg_neg]
  intro t
  have hD := transverseForcedHistory_gramDerivative hT g w J G S p W c hp hw₀ hJS hGram t
  change HasDerivWithinAt _ ((Q t).adjoint (f t)-S t (W t)) (Icc 0 T) (t:ℝ) at hD
  rw [sub_eq_add_neg,hS] at hD
  exact transverseHistory_normalizedDerivative_of_closedTrace hT Q Q₁ W hUnit t
    ((Q t).adjoint (f t)) (hQ t) hD

end ChaplyginBlowup.Ray
