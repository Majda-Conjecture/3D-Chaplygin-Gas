import ChaplyginBlowup.TransverseForcedHistoryProjection

/-! Read the same projected history through the inverse Gram matrix and
the continuous backwards primitive on the closed historical interval. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 6800000 in
theorem exists_transverseForcedHistory_continuous_of_projection
    {T : ℝ} (hT : 0 ≤ T)
    (G J : TimeL2 T E →L[ℝ] TimeL2 T E)
    (M N : Trace T (E →L[ℝ] E))
    (hN : ∀ t v, N t (M t v) = v) (hM : ∀ t v, M t (N t v) = v)
    (F w : TimeL2 T E) (C : E)
    (hGram : (G w : ℝ → E) =ᵐ[timeMeasure T] fun t => (traceExtension hT M t) (w t))
    (hEq : transverseHistoryOperator hT G J w+timeBackwardIntegral hT F = timeConstant T C) :
    ∃ W : Trace T E, (w : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT W ∧
      ∀ t, M t (W t) = C-totalTimeIntegral hT (F-J w)+primitiveTrace hT (F-J w) t := by
  let d := F-J w
  let I := timeBackwardIntegral (E := E) hT
  have hg : G w+I d = timeConstant T C := by
    change G w-I (J w)+I F = timeConstant T C at hEq
    rw [show G w+I d = G w-I (J w)+I F by rw [show d = F-J w from rfl,map_sub]; abel]
    exact hEq
  let Q : Trace T E := ContinuousMap.const _ C-
    (ContinuousMap.const _ (totalTimeIntegral hT d)-primitiveTrace hT d)
  have hc (x : E) : traceToLp hT (ContinuousMap.const _ x : Trace T E) = timeConstant T x := by
    apply Lp.ext
    filter_upwards [traceToLp_ae hT (ContinuousMap.const _ x : Trace T E),timeConstant_ae (T := T) x] with s hs ht
    exact hs.trans ht.symm
  have hQ : traceToLp hT Q = G w := by
    dsimp only [Q]
    rw [map_sub,map_sub,hc,hc]
    change timeConstant T C-I d = G w
    exact sub_eq_iff_eq_add.mpr hg.symm
  let W : Trace T E := ⟨fun t => N t (Q t),N.continuous.clm_apply Q.continuous⟩
  refine ⟨W,?_,?_⟩
  · have hPhys := traceToLp_ae hT Q
    rw [hQ] at hPhys
    filter_upwards [hGram,hPhys] with t ht hp
    let t' := projIcc 0 T hT t
    have he : M t' (w t) = Q t' := ht.symm.trans hp
    change w t = N t' (Q t')
    rw [← he,hN]
  · intro t
    change M t (N t (Q t)) = _
    rw [hM]
    change C-(totalTimeIntegral hT d-primitiveTrace hT d t) = C-totalTimeIntegral hT d+primitiveTrace hT d t
    abel

end ChaplyginBlowup.Ray
