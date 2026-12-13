import ChaplyginBlowup.TimeDerivativeProjection
import ChaplyginBlowup.TimeInnerParts

/-! The backwards Bochner integral is the adjoint of the forward integral. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

set_option maxHeartbeats 900000 in
theorem trace_primitiveGraph (hT : 0 < T) (u : TimeL2 T E) :
    trace hT (⟨primitiveGraph hT.le u, primitiveGraph_mem_H1 hT u⟩ : H1 (E := E) T) =
      primitiveTrace hT.le u := by
  let w : H1 (E := E) T := ⟨primitiveGraph hT.le u, primitiveGraph_mem_H1 hT u⟩
  have hRep := (trace_ae_eq hT w).symm.trans (traceToLp_ae hT.le (primitiveTrace hT.le u))
  have hm : timeMeasure T ≠ 0 := by
    intro h
    have hμ : timeMeasure T univ = ENNReal.ofReal T := by
      simp [timeMeasure, Real.volume_Ioc]
    rw [h] at hμ
    have he : ENNReal.ofReal T = 0 := hμ.symm
    exact (ENNReal.ofReal_pos.mpr hT).ne' he
  let : (ae (timeMeasure T)).NeBot := ae_neBot.mpr hm
  obtain ⟨t,hte,ht⟩ := (hRep.and (ae_restrict_mem measurableSet_Ioc)).exists
  let s : Icc (0 : ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
  have he : trace hT w s = primitiveTrace hT.le u s := by
    change (trace hT w) (projIcc 0 T hT.le t) =
      (primitiveTrace hT.le u) (projIcc 0 T hT.le t) at hte
    rwa [projIcc_of_mem hT.le s.2] at hte
  have htI := trace_sub_eq_integral hT w (leftEndpoint hT.le) s s.2.1
  have hZero : trace hT w (leftEndpoint hT.le) = 0 := by
    change trace hT w s - trace hT w (leftEndpoint hT.le) = ∫ t in 0..s.1, u t at htI
    rw [he, ← primitiveTrace_apply hT.le u s] at htI
    exact (sub_eq_self.mp htI)
  apply ContinuousMap.ext
  intro r
  have hd := trace_sub_eq_integral hT w (leftEndpoint hT.le) r r.2.1
  change trace hT w r - trace hT w (leftEndpoint hT.le) = ∫ t in 0..r.1, u t at hd
  rwa [hZero, sub_zero, ← primitiveTrace_apply hT.le u r] at hd

/-- The integral from the present time to (T), defined on actual time (L²). -/
def timeBackwardIntegral (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] TimeL2 T E :=
  (timeConstant T).comp (totalTimeIntegral hT) - timeForwardIntegral hT

theorem timeForwardIntegral_ae (hT : 0 ≤ T) (u : TimeL2 T E) :
    (timeForwardIntegral hT u : ℝ → E) =ᵐ[timeMeasure T] fun t => ∫ s in 0..t, u s := by
  filter_upwards [traceToLp_ae hT (primitiveTrace hT u), ae_restrict_mem measurableSet_Ioc] with t he ht
  let s : Icc (0 : ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
  change timeForwardIntegral hT u t = (primitiveTrace hT u) (projIcc 0 T hT t) at he
  rw [projIcc_of_mem hT s.2, primitiveTrace_apply] at he
  exact he

set_option maxHeartbeats 950000 in
theorem timeBackwardIntegral_ae (hT : 0 ≤ T) (u : TimeL2 T E) :
    (timeBackwardIntegral hT u : ℝ → E) =ᵐ[timeMeasure T] fun t => ∫ s in t..T, u s := by
  let : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have hi : IntervalIntegrable (u : ℝ → E) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num)))
  filter_upwards [timeConstant_ae (totalTimeIntegral hT u), timeForwardIntegral_ae hT u,
    Lp.coeFn_sub (timeConstant T (totalTimeIntegral hT u)) (timeForwardIntegral hT u),
    ae_restrict_mem measurableSet_Ioc] with t hc hf hs ht
  change timeBackwardIntegral hT u t = timeConstant T (totalTimeIntegral hT u) t - timeForwardIntegral hT u t at hs
  rw [hs, hc, hf, totalTimeIntegral_apply]
  have hi₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
    (hi₀.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have hb := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    (hi₀.mono_set (Ioc_subset_Ioc ht.1.le le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb, add_sub_cancel_left]

set_option maxHeartbeats 1100000 in
/-- Integration over the two time triangles gives the exact adjoint identity. -/
theorem timeForwardIntegral_adjoint (hT : 0 < T) :
    (timeForwardIntegral (E := E) hT.le).adjoint = timeBackwardIntegral hT.le := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  let q (d : TimeL2 T E) : H1 (E := E) T :=
    ⟨primitiveGraph hT.le d, primitiveGraph_mem_H1 hT d⟩
  have he := H1_inner_time_parts hT (q u) (q v)
  rw [show trace hT (q u) = primitiveTrace hT.le u from trace_primitiveGraph hT u,
    show trace hT (q v) = primitiveTrace hT.le v from trace_primitiveGraph hT v] at he
  have h0 (d : TimeL2 T E) : primitiveTrace hT.le d (leftEndpoint hT.le) = 0 := by
    rw [primitiveTrace_apply]
    exact intervalIntegral.integral_same
  have h1 (d : TimeL2 T E) : primitiveTrace hT.le d (rightEndpoint hT.le) = totalTimeIntegral hT.le d := rfl
  simp only [h0,h1,inner_zero_right,sub_zero] at he
  change ⟪u,timeForwardIntegral hT.le v⟫ + ⟪timeForwardIntegral hT.le u,v⟫ =
    ⟪totalTimeIntegral hT.le u,totalTimeIntegral hT.le v⟫ at he
  rw [timeBackwardIntegral, sub_apply, comp_apply, inner_sub_left, inner_timeConstant_left hT.le]
  linarith only [he]

theorem timeMeanZeroProjection_backwardIntegral_norm_le (hT : 0 < T) :
    ‖(timeMeanZeroProjection (E := E) hT.le).comp (timeBackwardIntegral hT.le)‖ ≤ T / Real.pi := by
  have hP : (timeMeanZeroProjection (E := E) hT.le).adjoint = timeMeanZeroProjection hT.le := by
    rw [timeMeanZeroProjection_eq_starProjection hT]
    exact (isSelfAdjoint_starProjection _).star_eq
  rw [← timeForwardIntegral_adjoint hT, ← hP, ← adjoint_comp, LinearIsometryEquiv.norm_map]
  exact timeForwardIntegral_meanZero_norm_le (E := E) hT

end ChaplyginBlowup.TimeSobolev
