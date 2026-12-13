import ChaplyginBlowup.TimeBackwardIntegral

/-! The unique zero-average primitive on the actual time interval,
with its quantitative map into the closed trace space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem intervalIntegral_traceToLp_eq {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T E) (t : Icc (0:ℝ) T) :
    (∫ s in (0:ℝ)..(t:ℝ), (traceToLp hT U) s) =
      ∫ s in (0:ℝ)..(t:ℝ), traceExtension hT U s := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le t.property.1]
  have hμ : (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ)) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl
  exact (traceToLp_ae hT U).filter_mono (ae_mono hμ)

omit [CompleteSpace E] in
theorem traceToLp_const_eq_timeConstant {T : ℝ} (hT : 0 ≤ T) (z : E) :
    traceToLp hT (ContinuousMap.const (Icc (0:ℝ) T) z) = timeConstant T z := by
  apply Lp.ext
  exact (traceToLp_ae hT (ContinuousMap.const (Icc (0:ℝ) T) z)).trans (timeConstant_ae z).symm

theorem norm_totalTimeIntegral_traceToLp_le {T : ℝ} (hT : 0 ≤ T) (U : Trace T E) :
    ‖totalTimeIntegral hT (traceToLp hT U)‖ ≤ T*‖U‖ := by
  have he := intervalIntegral_traceToLp_eq hT U (rightEndpoint hT)
  change (∫ s in (0:ℝ)..T, (traceToLp hT U) s) =
    (∫ s in (0:ℝ)..T, traceExtension hT U s) at he
  rw [totalTimeIntegral_apply,he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := T) (f := traceExtension hT U)
    (fun s _ => U.norm_coe_le_norm (projIcc 0 T hT s))
  simpa only [sub_zero,abs_of_nonneg hT,mul_comm ‖U‖ T] using h

/-- Integrate from the left endpoint and remove the time average. -/
def meanZeroPrimitive {T : ℝ} (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] Trace T E :=
  let V := primitiveTrace hT
  let B : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  V-B.comp ((T⁻¹ • totalTimeIntegral hT).comp ((traceToLp hT).comp V))

set_option maxHeartbeats 11000000 in
theorem meanZeroPrimitive_norm_le {T : ℝ} (hT : 0 < T) :
    ‖meanZeroPrimitive (E := E) hT.le‖ ≤ 2*Real.sqrt T := by
  let V := primitiveTrace (E := E) hT.le
  have hC : 0 ≤ 2*Real.sqrt T := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  apply (meanZeroPrimitive (E := E) hT.le).opNorm_le_bound hC
  intro r
  have hV : ‖V r‖ ≤ Real.sqrt T*‖r‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg r))).mpr
    intro t
    change ‖primitiveTrace hT.le r t‖ ≤ Real.sqrt T*‖r‖
    rw [primitiveTrace_apply]
    exact (norm_intervalIntegral_le le_rfl t.property.1 t.property.2 r).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [t.property.2])) (norm_nonneg r))
  let z := T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le (V r))
  have hz : ‖z‖ ≤ ‖V r‖ := calc
    _ = T⁻¹*‖totalTimeIntegral hT.le (traceToLp hT.le (V r))‖ := by
      rw [show z = T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le (V r)) from rfl,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    _ ≤ T⁻¹*(T*‖V r‖) :=
      mul_le_mul_of_nonneg_left (norm_totalTimeIntegral_traceToLp_le hT.le (V r))
        (inv_nonneg.mpr hT.le)
    _ = ‖V r‖ := by rw [← mul_assoc,inv_mul_cancel₀ hT.ne',one_mul]
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg r))).mpr
  intro t
  change ‖V r t-z‖ ≤ _
  calc
    _ ≤ ‖V r t‖+‖z‖ := norm_sub_le _ _
    _ ≤ ‖V r‖+‖V r‖ := add_le_add ((V r).norm_coe_le_norm t) hz
    _ ≤ (Real.sqrt T*‖r‖)+(Real.sqrt T*‖r‖) := add_le_add hV hV
    _ = _ := by ring

set_option maxHeartbeats 11000000 in
theorem trace_eq_const_add_primitive_of_rate {T : ℝ} (hT : 0 ≤ T)
    (U D : Trace T E)
    (hDer : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT U)
      (D t) (Icc 0 T) (t:ℝ)) :
    U = ContinuousMap.const (Icc (0:ℝ) T) (U (leftEndpoint hT))+
      primitiveTrace hT (traceToLp hT D) := by
  have hUc : Continuous (traceExtension hT U) := U.continuous.comp continuous_projIcc
  have hDc : Continuous (traceExtension hT D) := D.continuous.comp continuous_projIcc
  apply ContinuousMap.ext
  intro t
  have hFTC : (∫ s in (0:ℝ)..(t:ℝ), traceExtension hT D s) =
      traceExtension hT U t-traceExtension hT U 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
      hUc.continuousOn ?_ (hDc.intervalIntegrable _ _)
    intro s hs
    have hsT := hs.2.trans_le t.property.2
    have hin : s ∈ Icc 0 T := ⟨hs.1.le,hsT.le⟩
    have hd := (hDer ⟨s,hin⟩).hasDerivAt (Icc_mem_nhds hs.1 hsT)
    simpa only [traceExtension,projIcc_of_mem hT hin] using hd.hasDerivWithinAt (s := Ioi s)
  change U t = U (leftEndpoint hT)+primitiveTrace hT (traceToLp hT D) t
  rw [primitiveTrace_apply,intervalIntegral_traceToLp_eq,hFTC]
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  simp only [traceExtension,projIcc_of_mem hT t.property,projIcc_of_mem hT h₀,
    Subtype.eta,leftEndpoint]
  abel

set_option maxHeartbeats 11000000 in
theorem trace_eq_meanZeroPrimitive_of_hasDerivWithinAt {T : ℝ} (hT : 0 < T)
    (U D : Trace T E)
    (hDer : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le U)
      (D t) (Icc 0 T) (t:ℝ)) (hMean : totalTimeIntegral hT.le (traceToLp hT.le U) = 0) :
    U = meanZeroPrimitive hT.le (traceToLp hT.le D) := by
  let W := primitiveTrace hT.le (traceToLp hT.le D)
  let a := U (leftEndpoint hT.le)
  let B : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  have hRep : U = B a+W := trace_eq_const_add_primitive_of_rate hT.le U D hDer
  have hm : T • a+totalTimeIntegral hT.le (traceToLp hT.le W) = 0 := by
    have h := hMean
    rw [hRep,map_add,map_add] at h
    change totalTimeIntegral hT.le (traceToLp hT.le (ContinuousMap.const (Icc (0:ℝ) T) a))+
      totalTimeIntegral hT.le (traceToLp hT.le W) = 0 at h
    rw [traceToLp_const_eq_timeConstant,totalTimeIntegral_timeConstant] at h
    exact h
  have ha : a = -(T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le W)) := by
    have h := congrArg (fun z : E => T⁻¹ • z) hm
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hT.ne',one_smul,smul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hRep,ha,map_neg]
  change -B (T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le W))+W =
    W-B (T⁻¹ • totalTimeIntegral hT.le (traceToLp hT.le W))
  abel

end ChaplyginBlowup.TimeSobolev
