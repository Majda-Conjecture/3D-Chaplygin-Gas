import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! The continuous representative of the time Sobolev graph on the closed interval.
Evaluation on the graph agrees with the original smooth values and preserves the
two zero traces of the compactly supported core. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions Interval RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 1600000

abbrev Trace (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

def leftEndpoint {T : ℝ} (hT : 0 ≤ T) : Icc (0 : ℝ) T := ⟨0, le_rfl,hT⟩

def rightEndpoint {T : ℝ} (hT : 0 ≤ T) : Icc (0 : ℝ) T := ⟨T, hT,le_rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def smoothInH1 (T : ℝ) : smoothPaths E →ₗ[ℝ] H1 (E := E) T :=
  (smoothGraph (E := E) T).codRestrict (H1 T)
    (fun f => (smoothGraph (E := E) T).range.le_topologicalClosure ⟨f,rfl⟩)

omit [CompleteSpace E] in
theorem denseRange_smoothInH1 (T : ℝ) : DenseRange (smoothInH1 (E := E) T) := by
  intro w
  rw [closure_subtype]
  apply closure_mono _ w.property
  rintro _ ⟨f,rfl⟩
  exact ⟨smoothInH1 T f,⟨f,rfl⟩,rfl⟩

def testInH10 (T : ℝ) : 𝓓(timeInterior T, E) →ₗ[ℝ] H10 (E := E) T :=
  (testGraph (E := E) T).codRestrict (H10 T)
    (fun f => (testGraph (E := E) T).range.le_topologicalClosure ⟨f,rfl⟩)

omit [CompleteSpace E] in
theorem denseRange_testInH10 (T : ℝ) : DenseRange (testInH10 (E := E) T) := by
  intro w
  rw [closure_subtype]
  apply closure_mono _ w.property
  rintro _ ⟨f,rfl⟩
  exact ⟨testInH10 T f,⟨f,rfl⟩,rfl⟩

def H10InH1 (T : ℝ) (w : H10 (E := E) T) : H1 (E := E) T :=
  ⟨w,H10_le_H1 T w.property⟩

omit [CompleteSpace E] in
theorem continuous_H10InH1 (T : ℝ) : Continuous (H10InH1 (E := E) T) :=
  continuous_subtype_val.subtype_mk _

def smoothTrace (T : ℝ) : smoothPaths E →ₗ[ℝ] Trace T E where
  toFun f := ⟨fun t => (f : ℝ → E) t,(smoothPaths_contDiff f).continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompleteSpace E] in
theorem smoothTrace_apply (T : ℝ) (f : smoothPaths E) (t : Icc (0 : ℝ) T) :
    smoothTrace T f t = (f : ℝ → E) t := rfl

private theorem smooth_diff_le {T : ℝ} (hT : 0 ≤ T) (f : smoothPaths E)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ‖(f : ℝ → E) b - (f : ℝ → E) a‖ ≤ Real.sqrt T * ‖(smoothGraph T f).snd‖ := by
  have horder {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ T) (huv : u ≤ v) :
      ‖(f : ℝ → E) v - (f : ℝ → E) u‖ ≤ Real.sqrt T * ‖(smoothGraph T f).snd‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    have hI : IntervalIntegrable (fun t => ‖deriv (f : ℝ → E) t‖^2) volume 0 T :=
      ((smoothPaths_contDiff_one f).continuous_deriv_one.norm.pow 2).intervalIntegrable 0 T
    have hi : (∫ t in u..v, ‖deriv (f : ℝ → E) t‖^2) ≤ ‖(smoothGraph T f).snd‖^2 := by
      rw [timeL2_norm_sq_of_ae hT (smoothGraph_snd_ae T f)]
      exact intervalIntegral.integral_mono_interval hu huv hv
        (Eventually.of_forall fun _ => sq_nonneg _) hI
    calc
      ‖(f : ℝ → E) v - (f : ℝ → E) u‖^2 ≤ (v-u)*(∫ t in u..v, ‖deriv (f : ℝ → E) t‖^2) :=
        time_trace_smooth huv (smoothPaths_contDiff_one f)
      _ ≤ (v-u)*‖(smoothGraph T f).snd‖^2 := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr huv)
      _ ≤ T*‖(smoothGraph T f).snd‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (Real.sqrt T * ‖(smoothGraph T f).snd‖)^2 := by rw [mul_pow, Real.sq_sqrt hT]
  rcases le_total a b with hab | hba
  · exact horder ha.1 hb.2 hab
  · rw [norm_sub_rev]
    exact horder hb.1 ha.2 hba

theorem smoothTrace_norm_le {T : ℝ} (hT : 0 < T) (f : smoothPaths E) :
    ‖smoothTrace T f‖ ≤ ‖(smoothGraph T f).fst‖ / Real.sqrt T +
      Real.sqrt T * ‖(smoothGraph T f).snd‖ := by
  have hsqrt := Real.sqrt_pos.2 hT
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0,le_rfl,hT.le⟩ (smoothPaths_contDiff f).continuous.norm.continuousOn
  have hL : ‖(f : ℝ → E) s‖ ≤ ‖(smoothGraph T f).fst‖ / Real.sqrt T := by
    apply (le_div_iff₀ hsqrt).mpr
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt.le) (norm_nonneg _)).mp
    have hI : IntervalIntegrable (fun t => ‖(f : ℝ → E) t‖^2) volume 0 T :=
      ((smoothPaths_contDiff f).continuous.norm.pow 2).intervalIntegrable 0 T
    have hi : (∫ _ in 0..T, ‖(f : ℝ → E) s‖^2) ≤ ∫ t in 0..T, ‖(f : ℝ → E) t‖^2 :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hI
        (fun _ ht => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin ht))
    rw [mul_pow, Real.sq_sqrt hT.le, timeL2_norm_sq_of_ae hT.le (smoothGraph_fst_ae T f)]
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [smoothTrace_apply]
  have h := norm_add_le ((f : ℝ → E) t - (f : ℝ → E) s) ((f : ℝ → E) s)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add (smooth_diff_le hT.le f hs t.property) hL).trans_eq (add_comm ..))

private theorem smoothTrace_graph_bound {T : ℝ} (hT : 0 < T) (f : smoothPaths E) :
    ‖smoothTrace T f‖ ≤ ((Real.sqrt T)⁻¹ + Real.sqrt T) * ‖smoothInH1 T f‖ := by
  change ‖smoothTrace T f‖ ≤ ((Real.sqrt T)⁻¹ + Real.sqrt T) * ‖smoothGraph T f‖
  calc
    _ ≤ ‖(smoothGraph T f).fst‖ / Real.sqrt T + Real.sqrt T * ‖(smoothGraph T f).snd‖ :=
      smoothTrace_norm_le hT f
    _ ≤ ‖smoothGraph T f‖ / Real.sqrt T + Real.sqrt T * ‖smoothGraph T f‖ :=
      add_le_add (div_le_div_of_nonneg_right (WithLp.norm_fst_le _ (smoothGraph T f)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (smoothGraph T f)) (Real.sqrt_nonneg _))
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The unique continuous extension of real point evaluation on smooth paths. -/
def trace {T : ℝ} (_hT : 0 < T) : H1 (E := E) T →L[ℝ] Trace T E :=
  (smoothTrace T).extendOfNorm (smoothInH1 T)

set_option backward.isDefEq.respectTransparency false in
theorem trace_smooth {T : ℝ} (hT : 0 < T) (f : smoothPaths E) :
    trace hT (smoothInH1 T f) = smoothTrace T f := by
  let e : smoothPaths E →ₗ[ℝ] H1 (E := E) T := smoothInH1 T
  let V : smoothPaths E →ₗ[ℝ] Trace T E := smoothTrace T
  have hd : DenseRange e := denseRange_smoothInH1 (E := E) T
  have hb : ∃ C : ℝ, ∀ v : smoothPaths E, ‖V v‖ ≤ C*‖e v‖ :=
    ⟨(Real.sqrt T)⁻¹+Real.sqrt T,fun v => smoothTrace_graph_bound hT v⟩
  change (V.extendOfNorm e) (e f) = V f
  exact LinearMap.extendOfNorm_eq (f := V) (e := e) hd hb f

theorem trace_norm_le {T : ℝ} (hT : 0 < T) (w : H1 (E := E) T) :
    ‖trace hT w‖ ≤ ‖(w : Graph T E).fst‖ / Real.sqrt T +
      Real.sqrt T * ‖(w : Graph T E).snd‖ := by
  have hfst : Continuous (fun v : H1 (E := E) T => (v : Graph T E).fst) :=
    (WithLp.continuous_fst 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  have hsnd : Continuous (fun v : H1 (E := E) T => (v : Graph T E).snd) :=
    (WithLp.continuous_snd 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  refine (denseRange_smoothInH1 T).induction_on w ?_ ?_
  · exact isClosed_le (trace hT).continuous.norm
      ((hfst.norm.div_const _).add (continuous_const.mul hsnd.norm))
  · intro f
    rw [trace_smooth hT]
    exact smoothTrace_norm_le hT f

def traceExtension {T : ℝ} (hT : 0 ≤ T) (u : Trace T E) (t : ℝ) : E :=
  u (projIcc 0 T hT t)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem traceExtension_memLp {T : ℝ} (hT : 0 ≤ T) (u : Trace T E) :
    MemLp (traceExtension hT u) 2 (timeMeasure T) :=
  memLp_of_continuousOn (u.continuous.comp continuous_projIcc).continuousOn

private def traceToLpLinear {T : ℝ} (hT : 0 ≤ T) : Trace T E →ₗ[ℝ] TimeL2 T E where
  toFun u := (traceExtension_memLp hT u).toLp (traceExtension hT u)
  map_add' u v := MemLp.toLp_add (traceExtension_memLp hT u) (traceExtension_memLp hT v)
  map_smul' c u := MemLp.toLp_const_smul c (traceExtension_memLp hT u)

omit [CompleteSpace E] in
private theorem traceToLpLinear_norm {T : ℝ} (hT : 0 ≤ T) (u : Trace T E) :
    ‖traceToLpLinear hT u‖ ≤ Real.sqrt T * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  have he : ((traceToLpLinear hT u : TimeL2 T E) : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT u :=
    MemLp.coeFn_toLp (traceExtension_memLp hT u)
  have hI : IntervalIntegrable (fun t => ‖traceExtension hT u t‖^2) volume 0 T :=
    ((u.continuous.comp continuous_projIcc).norm.pow 2).intervalIntegrable 0 T
  rw [timeL2_norm_sq_of_ae hT he, mul_pow, Real.sq_sqrt hT]
  have h : (∫ t in 0..T, ‖traceExtension hT u t‖^2) ≤ ∫ _ in 0..T, ‖u‖^2 :=
    intervalIntegral.integral_mono_on hT hI intervalIntegrable_const
      (fun t _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (u.norm_coe_le_norm _))
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

def traceToLp {T : ℝ} (hT : 0 ≤ T) : Trace T E →L[ℝ] TimeL2 T E :=
  (traceToLpLinear hT).mkContinuous (Real.sqrt T) (traceToLpLinear_norm hT)

omit [CompleteSpace E] in
theorem traceToLp_ae {T : ℝ} (hT : 0 ≤ T) (u : Trace T E) :
    (traceToLp hT u : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT u :=
  MemLp.coeFn_toLp (traceExtension_memLp hT u)

/-- The trace is a representative of the original Sobolev function. -/
theorem trace_toLp {T : ℝ} (hT : 0 < T) (w : H1 (E := E) T) :
    traceToLp hT.le (trace hT w) = (w : Graph T E).fst := by
  have hfst : Continuous (fun v : H1 (E := E) T => (v : Graph T E).fst) :=
    (WithLp.continuous_fst 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  refine (denseRange_smoothInH1 T).induction_on w ?_ ?_
  · exact isClosed_eq ((traceToLp hT.le).continuous.comp (trace hT).continuous) hfst
  · intro f
    rw [trace_smooth hT]
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (smoothTrace T f), smoothGraph_fst_ae T f,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hu hv ht
    change traceToLp hT.le (smoothTrace T f) t = (smoothGraph T f).fst t
    rw [hu,hv,traceExtension,projIcc_of_mem _ (Ioc_subset_Icc_self ht)]
    exact smoothTrace_apply T f _

theorem trace_ae_eq {T : ℝ} (hT : 0 < T) (w : H1 (E := E) T) :
    ((w : Graph T E).fst : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT.le (trace hT w) := by
  rw [← trace_toLp hT w]
  exact traceToLp_ae hT.le (trace hT w)

theorem H10_trace_endpoints {T : ℝ} (hT : 0 < T) (w : H10 (E := E) T) :
    trace hT (H10InH1 T w) (leftEndpoint hT.le) = 0 ∧
      trace hT (H10InH1 T w) (rightEndpoint hT.le) = 0 := by
  have hc : Continuous (fun v : H10 (E := E) T => trace hT (H10InH1 T v)) :=
    (trace hT).continuous.comp (continuous_H10InH1 T)
  have ht (t : Icc (0 : ℝ) T) :
      IsClosed {v : H10 (E := E) T | trace hT (H10InH1 T v) t = 0} :=
    isClosed_eq ((ContinuousMap.evalCLM ℝ t).continuous.comp hc) continuous_const
  refine (denseRange_testInH10 T).induction_on w ((ht _).inter (ht _)) ?_
  intro f
  have he : H10InH1 T (testInH10 T f) = smoothInH1 T (testPath T f) := rfl
  rw [he,trace_smooth hT]
  obtain ⟨a,b,ha,_,hb,hzero⟩ := testPath_interior_support hT f
  change f 0 = 0 ∧ f T = 0
  exact ⟨hzero 0 (Or.inl ha.le),hzero T (Or.inr hb.le)⟩

end ChaplyginBlowup.TimeSobolev
