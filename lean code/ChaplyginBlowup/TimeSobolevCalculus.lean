import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The fundamental theorem and the one-endpoint estimate on the time Sobolev graph.
The derivative appearing in both is the graph's actual Lebesgue L² coordinate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E]

section L2Integral

variable [NormedSpace ℝ E] {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] in
private theorem memLp_one_of_two (u : Lp E 2 μ) : MemLp (u : X → E) 1 μ :=
  (Lp.memLp u).mono_exponent (by norm_num)

private def lpOneOfTwoLinear : Lp E 2 μ →ₗ[ℝ] Lp E 1 μ where
  toFun u := (memLp_one_of_two μ u).toLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_one_of_two μ (u+v)).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_one_of_two μ u).toLp u) ((memLp_one_of_two μ v).toLp v),
      (memLp_one_of_two μ u).coeFn_toLp,(memLp_one_of_two μ v).coeFn_toLp] with t huv h a hu hv
    exact huv.trans (h.trans ((congrArg₂ (· + ·) hu hv).symm.trans a.symm))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_one_of_two μ (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_one_of_two μ u).toLp u),
      (memLp_one_of_two μ u).coeFn_toLp] with t hcu h a hu
    exact hcu.trans (h.trans ((congrArg (fun x : E => c • x) hu).symm.trans a.symm))

private theorem lpOneOfTwoLinear_bound (u : Lp E 2 μ) :
    ‖lpOneOfTwoLinear μ u‖ ≤ Real.sqrt (μ univ).toReal * ‖u‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Lp.memLp u).aestronglyMeasurable
  rw [show (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal : ℝ) = 1/2 by norm_num] at h
  have hfin : μ univ ^ (1/2:ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hfin) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, mul_comm] at hh
  change ‖(memLp_one_of_two μ u).toLp u‖ ≤ Real.sqrt (μ univ).toReal * ‖u‖
  rw [Lp.norm_toLp,Lp.norm_def]
  exact hh

/-- Restricting an L² element to L¹ on a finite measure space keeps the same a.e. function. -/
def lpOneOfTwo : Lp E 2 μ →L[ℝ] Lp E 1 μ :=
  (lpOneOfTwoLinear μ).mkContinuous (Real.sqrt (μ univ).toReal) (lpOneOfTwoLinear_bound μ)

theorem lpOneOfTwo_ae (u : Lp E 2 μ) :
    (lpOneOfTwo μ u : X → E) =ᵐ[μ] u :=
  (memLp_one_of_two μ u).coeFn_toLp

theorem continuous_setIntegral_L2 [CompleteSpace E] (s : Set X) :
    Continuous (fun u : Lp E 2 μ => ∫ t in s, u t ∂μ) := by
  have he : (fun u : Lp E 2 μ => ∫ t in s, u t ∂μ) =
      (fun u : Lp E 1 μ => ∫ t in s, u t ∂μ) ∘ lpOneOfTwo μ := by
    funext u
    exact integral_congr_ae (ae_mono Measure.restrict_le_self (lpOneOfTwo_ae μ u).symm)
  rw [he]
  exact (continuous_setIntegral s).comp (lpOneOfTwo μ).continuous

theorem norm_setIntegral_L2_le [CompleteSpace E] (s : Set X) (u : Lp E 2 μ) :
    ‖∫ t in s, u t ∂μ‖ ≤ Real.sqrt (μ s).toReal * ‖u‖ := by
  let ν := μ.restrict s
  let v := LpToLpRestrictCLM X E ℝ μ 2 s u
  let w := lpOneOfTwo ν v
  have hw : (w : X → E) =ᵐ[ν] u :=
    (lpOneOfTwo_ae ν v).trans (LpToLpRestrictCLM_coeFn ℝ s u)
  have hv : ‖v‖ ≤ ‖u‖ := norm_Lp_toLp_restrict_le s u
  rw [integral_congr_ae hw.symm, ← L1.integral_eq_integral w]
  calc
    ‖L1.integral w‖ ≤ ‖w‖ := L1.norm_integral_le w
    _ ≤ Real.sqrt (ν univ).toReal * ‖v‖ := lpOneOfTwoLinear_bound ν v
    _ ≤ Real.sqrt (μ s).toReal * ‖u‖ := by
      rw [show ν univ = μ s by exact Measure.restrict_apply_univ s]
      exact mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)

end L2Integral

section Time

variable [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem subinterval_measure {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    (timeMeasure T).restrict (Ioc a b) = (volume : Measure ℝ).restrict (Ioc a b) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb)

theorem continuous_intervalIntegral {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Continuous (fun u : TimeL2 T E => ∫ t in a..b, u t) := by
  simp only [intervalIntegral.integral_of_le hab, ← subinterval_measure ha hb]
  exact continuous_setIntegral_L2 (timeMeasure T) _

theorem norm_intervalIntegral_le {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (u : TimeL2 T E) :
    ‖∫ t in a..b, u t‖ ≤ Real.sqrt (b-a) * ‖u‖ := by
  have hs : timeMeasure T (Ioc a b) = ENNReal.ofReal (b-a) := by
    rw [← Measure.restrict_apply_univ, subinterval_measure ha hb,
      Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [intervalIntegral.integral_of_le hab, ← subinterval_measure ha hb]
  simpa only [hs, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
    norm_setIntegral_L2_le (timeMeasure T) (Ioc a b) u

/-- The graph second coordinate is the L² time derivative of the traced path. -/
theorem trace_sub_eq_integral {T : ℝ} (hT : 0 < T) (u : H1 (E := E) T)
    (a b : Icc (0 : ℝ) T) (hab : (a : ℝ) ≤ b) :
    trace hT u b - trace hT u a = ∫ t in (a : ℝ)..(b : ℝ), (u : Graph T E).snd t := by
  have hev (s : Icc (0 : ℝ) T) : Continuous (fun v : H1 (E := E) T => trace hT v s) :=
    (ContinuousMap.evalCLM ℝ s).continuous.comp (trace hT).continuous
  have hsnd : Continuous (fun v : H1 (E := E) T => (v : Graph T E).snd) :=
    (WithLp.continuous_snd 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  refine (denseRange_smoothInH1 T).induction_on u (isClosed_eq ((hev b).sub (hev a))
    ((continuous_intervalIntegral a.property.1 hab b.property.2).comp hsnd)) ?_
  intro f
  have hrep : ((smoothGraph T f).snd : ℝ → E) =ᵐ[(volume : Measure ℝ).restrict (Ioc (a:ℝ) (b:ℝ))]
      deriv (f : ℝ → E) := by
    rw [← subinterval_measure a.property.1 b.property.2]
    exact ae_mono Measure.restrict_le_self (smoothGraph_snd_ae T f)
  have hInt : (∫ t in (a : ℝ)..(b : ℝ), (smoothGraph T f).snd t) =
      ∫ t in (a : ℝ)..(b : ℝ), deriv (f : ℝ → E) t := by
    simp only [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hrep
  change trace hT (smoothInH1 T f) b - trace hT (smoothInH1 T f) a =
    ∫ t in (a : ℝ)..(b : ℝ), (smoothGraph T f).snd t
  rw [trace_smooth hT, smoothTrace_apply, smoothTrace_apply, hInt]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (smoothPaths_differentiable f t).hasDerivAt)
    ((smoothPaths_contDiff_one f).continuous_deriv_one.intervalIntegrable a b)

theorem traceExtension_eq_integral {T : ℝ} (hT : 0 < T) (u : H1 (E := E) T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    traceExtension hT.le (trace hT u) t =
      trace hT u (leftEndpoint hT.le) + ∫ s in 0..t, (u : Graph T E).snd s := by
  rw [traceExtension,projIcc_of_mem _ ht]
  have h := trace_sub_eq_integral hT u (leftEndpoint hT.le) ⟨t,ht⟩ ht.1
  change trace hT u ⟨t,ht⟩ - trace hT u (leftEndpoint hT.le) =
    ∫ s in 0..t, (u : Graph T E).snd s at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The continuous representative has the graph's actual time derivative a.e. -/
theorem traceExtension_hasDerivAt_ae {T : ℝ} (hT : 0 < T) (u : H1 (E := E) T) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (traceExtension hT.le (trace hT u)) ((u : Graph T E).snd t) t := by
  let D := (u : Graph T E).snd
  have hInt : IntervalIntegrable (D : ℝ → E) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      ((Lp.memLp D).integrable (by norm_num))
  filter_upwards [ae_mono Measure.restrict_le_self hInt.ae_hasDerivAt_integral,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
    ae_mono Measure.restrict_le_self (Measure.ae_ne volume T)] with t hd ht hne
  have h0 : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have ht' : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT.le]
    exact Ioc_subset_Icc_self ht
  have hEq : traceExtension hT.le (trace hT u) =ᶠ[𝓝 t]
      (fun s => trace hT u (leftEndpoint hT.le) + ∫ r in 0..s, D r) := by
    filter_upwards [Ioo_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hne)] with s hs
    exact traceExtension_eq_integral hT u (Ioo_subset_Icc_self hs)
  exact ((hd ht' 0 h0).const_add (trace hT u (leftEndpoint hT.le))).congr_of_eventuallyEq hEq

theorem H10_derivative_integral_zero {T : ℝ} (hT : 0 < T) (u : H10 (E := E) T) :
    (∫ t in 0..T, (u : Graph T E).snd t) = 0 := by
  have he := H10_trace_endpoints hT u
  have h := trace_sub_eq_integral hT (H10InH1 T u) (leftEndpoint hT.le) (rightEndpoint hT.le) hT.le
  rw [he.1,he.2,sub_self] at h
  exact h.symm

theorem H1_poincare_one_end {T : ℝ} (hT : 0 < T) (u : H1 (E := E) T)
    (hu : trace hT u (leftEndpoint hT.le) = 0) :
    ‖(u : Graph T E).fst‖^2 ≤ T^2/2 * ‖(u : Graph T E).snd‖^2 := by
  let F := traceExtension hT.le (trace hT u)
  have hpt (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖F t‖^2 ≤ t * ‖(u : Graph T E).snd‖^2 := by
    let b : Icc (0 : ℝ) T := ⟨t,ht⟩
    have he := trace_sub_eq_integral hT u (leftEndpoint hT.le) b ht.1
    rw [hu,sub_zero] at he
    change trace hT u b = ∫ s in 0..t, (u : Graph T E).snd s at he
    have hle : ‖F t‖ ≤ Real.sqrt t * ‖(u : Graph T E).snd‖ := by
      change ‖trace hT u (projIcc 0 T hT.le t)‖ ≤ _
      rw [projIcc_of_mem _ ht]
      change ‖trace hT u b‖ ≤ _
      rw [he]
      simpa only [sub_zero] using norm_intervalIntegral_le le_rfl ht.1 ht.2 (u : Graph T E).snd
    simpa only [mul_pow,Real.sq_sqrt ht.1] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hle
  have hI : IntervalIntegrable (fun t => ‖F t‖^2) volume 0 T :=
    (((trace hT u).continuous.comp continuous_projIcc).norm.pow 2).intervalIntegrable 0 T
  have hJ : IntervalIntegrable (fun t => t * ‖(u : Graph T E).snd‖^2) volume 0 T :=
    (continuous_id'.mul continuous_const).intervalIntegrable 0 T
  have h := intervalIntegral.integral_mono_on hT.le hI hJ hpt
  rw [timeL2_norm_sq_of_ae hT.le (trace_ae_eq hT u)]
  rwa [intervalIntegral.integral_mul_const, integral_id, zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h

end Time

end ChaplyginBlowup.TimeSobolev
