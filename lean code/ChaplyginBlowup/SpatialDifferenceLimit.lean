import ChaplyginBlowup.SpatialDifferenceTests
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! A uniformly bounded true difference quotient gives the spatial weak derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Distributions ContDiff Topology RealInnerProductSpace ENNReal

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

abbrev differenceStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem differenceStep_pos (n : ℕ) : 0 < differenceStep n := by positivity

theorem differenceStep_le_one (n : ℕ) : differenceStep n ≤ 1 := by
  apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr
  rw [one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

omit [CompleteSpace K] in
private theorem compactTest_derivative_bound (φ : SpatialTest K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (φ : Space → K) x‖ ≤ C := by
  let f := fderiv ℝ (φ : Space → K)
  have hc : IsCompact (tsupport f) := φ.hasCompactSupport.fderiv ℝ
  have hf : Continuous f := φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (hc.image hf).isBounded
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have hz : f x = 0 := by
      by_contra h
      exact hx (subset_closure h)
    rw [show fderiv ℝ (φ : Space → K) x = f x from rfl, hz, norm_zero]
    exact le_max_right _ _

omit [CompleteSpace K] in
private theorem compactTest_translatedDifference_support (φ : SpatialTest K) (e : Space) :
    ∃ S : Set Space, IsCompact S ∧
      ∀ x ∉ S, ∀ h ∈ Icc (-1 : ℝ) 1, φ (-(h • e) + x) - φ x = 0 := by
  let F (y : Space × ℝ) := y.2 • e + y.1
  let R := tsupport (φ : Space → K)
  let S := R ∪ F '' (R ×ˢ Icc (-1 : ℝ) 1)
  have hF : Continuous F := (continuous_snd.smul continuous_const).add continuous_fst
  have hR : IsCompact R := φ.hasCompactSupport
  refine ⟨S,hR.union ((hR.prod isCompact_Icc).image hF),?_⟩
  intro x hx h hh
  have hA : φ x = 0 := by
    by_contra H
    exact hx (Or.inl (subset_closure H))
  have hB : φ (-(h • e) + x) = 0 := by
    by_contra H
    apply hx
    right
    refine ⟨(-(h • e) + x,h),⟨subset_closure H, hh⟩,?_⟩
    simp only [F, add_neg_cancel_left]
  rw [hA,hB,sub_zero]

omit [CompleteSpace K] in
set_option maxHeartbeats 1200000 in
private theorem compactTest_translatedDifference_tendsto (φ : SpatialTest K) (e x : Space) :
    Tendsto (fun h : ℝ => h⁻¹ • (φ (-(h • e) + x) - φ x)) (𝓝[≠] 0)
      (𝓝 (-(TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) x)) := by
  let f (h : ℝ) := φ (-(h • e) + x)
  have hdiff : DifferentiableAt ℝ (φ : Space → K) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hi : HasDerivAt (fun h : ℝ => -(h • e) + x) (-e) 0 := by
    simpa only [id_eq, one_smul, smul_neg] using (((hasDerivAt_id (0 : ℝ)).smul_const (-e)).add_const x)
  have hd : HasDerivAt f (-(TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) x) 0 := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hdiff.lineDeriv_eq_fderiv]
    have hdiff' : DifferentiableAt ℝ (φ : Space → K) (-((0 : ℝ) • e) + x) := by
      simpa only [zero_smul,neg_zero,zero_add] using hdiff
    have h := hdiff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
    simpa only [zero_smul,neg_zero,zero_add,map_neg, f,Function.comp_def] using h
  have h := hd.tendsto_slope_zero
  simpa only [zero_add,f,zero_smul,neg_zero] using h

omit [CompleteSpace K] in
set_option maxHeartbeats 3800000 in
/-- In the weak pairing, the genuine difference quotients converge to the
negative directional derivative of the test. -/
theorem spatialDifference_pairing_tendsto_zero (e : Space) (u : HilbertSpatialL2 K) (φ : SpatialTest K) :
    Tendsto (fun h : ℝ => ⟪spatialDifference e h u,spatialTestL2 φ⟫) (𝓝[≠] 0)
      (𝓝 (-⟪u,spatialTestL2 (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ)⟫)) := by
  obtain ⟨D,hD,hDiff⟩ := compactTest_derivative_bound φ
  obtain ⟨S,hS,hSupp⟩ := compactTest_translatedDifference_support φ e
  let f (h : ℝ) (x : Space) := h⁻¹ • (φ (-(h • e) + x) - φ x)
  let B (x : Space) := S.indicator (fun x => ‖u x‖ * (D * ‖e‖)) x
  have hDf : Differentiable ℝ (φ : Space → K) := φ.contDiff.differentiable (by simp)
  have hNorm (h : ℝ) (hh : h ≠ 0) (x : Space) : ‖f h x‖ ≤ D * ‖e‖ := by
    have H := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := (univ : Set Space)) (fun a _ => hDf a)
      (fun a _ => hDiff a) convex_univ (mem_univ x) (mem_univ (-(h • e) + x))
    rw [add_sub_cancel_right, norm_neg, norm_smul] at H
    calc
      _ = ‖h⁻¹‖ * ‖φ (-(h • e) + x) - φ x‖ := norm_smul _ _
      _ ≤ ‖h⁻¹‖ * (D * (‖h‖ * ‖e‖)) := mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _ = _ := by
        rw [norm_inv, Real.norm_eq_abs]
        field_simp [abs_ne_zero.mpr hh]
  have hIB : Integrable B (volume : Measure Space) := by
    let : IsFiniteMeasure ((volume : Measure Space).restrict S) := ⟨by
      simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top (μ := (volume : Measure Space))⟩
    have hu : MemLp (u : Space → K) 2 ((volume : Measure Space).restrict S) :=
      (Lp.memLp u).mono_measure Measure.restrict_le_self
    have hI : Integrable (fun x => ‖u x‖) ((volume : Measure Space).restrict S) :=
      memLp_one_iff_integrable.mp (hu.norm.mono_exponent (by norm_num))
    exact (integrable_indicator_iff hS.measurableSet).mpr (hI.mul_const (D * ‖e‖))
  have hSmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Icc (-1 : ℝ) 1 ∧ h ≠ 0 := by
    have h : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with h hh h₀
    exact ⟨hh, h₀⟩
  have hIntegrals :
      Tendsto (fun h : ℝ => ∫ x, ⟪u x,f h x⟫) (𝓝[≠] 0)
        (𝓝 (∫ x, ⟪u x,-(TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) x⟫)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hIB ?_
    · filter_upwards with h
      have hf : Continuous (f h) :=
        continuous_const.smul ((φ.contDiff.continuous.comp (continuous_const.add continuous_id)).sub
          φ.contDiff.continuous)
      exact (Lp.aestronglyMeasurable u).inner hf.aestronglyMeasurable
    · filter_upwards [hSmall] with h hh
      filter_upwards with x
      change ‖⟪u x,f h x⟫‖ ≤ S.indicator (fun x => ‖u x‖ * (D * ‖e‖)) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hNorm h hh.2 x) (norm_nonneg _))
      · have hb : f h x = 0 := by
          dsimp only [f]
          rw [hSupp x hx h hh.1, smul_zero]
        rw [indicator_of_notMem hx, hb, inner_zero_right,norm_zero]
    · filter_upwards with x
      have hc : Continuous (fun y : K => ⟪u x,y⟫) := continuous_const.inner continuous_id
      exact (hc.tendsto _).comp (compactTest_translatedDifference_tendsto φ e x)
  have hPair : (fun h : ℝ => ⟪spatialDifference e h u,spatialTestL2 φ⟫)
      = fun h => ∫ x, ⟪u x,f h x⟫ :=
    funext fun h => spatialDifference_pairing e h u φ
  have hEq : (∫ x, ⟪u x,-(TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) x⟫) =
      -⟪u,spatialTestL2 (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ)⟫ := by
    rw [L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [spatialTestL2_ae (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ)] with x hx
    rw [hx,inner_neg_right]
  rwa [hPair,← hEq]

omit [CompleteSpace K] in
theorem spatialDifference_pairing_tendsto (e : Space) (u : HilbertSpatialL2 K) (φ : SpatialTest K) :
    Tendsto (fun n => ⟪spatialDifference e (differenceStep n) u,spatialTestL2 φ⟫) atTop
      (𝓝 (-⟪u,spatialTestL2 (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ)⟫)) := by
  have hSeq : Tendsto differenceStep atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => ?_⟩
    exact (differenceStep_pos n).ne'
  exact (spatialDifference_pairing_tendsto_zero e u φ).comp hSeq

/-- The difference-quotient bound yields a genuine square-integrable weak
directional derivative with the same bound. -/
theorem exists_spatialWeakDerivative_of_difference_bound (e : Space) (u : HilbertSpatialL2 K)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ h ∈ Ioc (0 : ℝ) 1, ‖spatialDifference e h u‖ ≤ C) :
    ∃ w : HilbertSpatialL2 K, IsSpatialWeakDerivative e u w ∧ ‖w‖ ≤ C := by
  apply exists_spatialWeakDerivative_of_bounded_tests e u hC
  intro φ
  have ht := (continuous_abs.tendsto _).comp (spatialDifference_pairing_tendsto e u φ)
  rw [abs_neg] at ht
  apply le_of_tendsto ht
  exact Eventually.of_forall fun n => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hBound _ ⟨differenceStep_pos n,differenceStep_le_one n⟩) (norm_nonneg _))


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2200000 in
/-- The translated difference of a compact smooth scalar kernel may be
differentiated under a uniformly bounded continuous Banach-valued average. -/
theorem tendsto_integral_spatialTest_translatedDifference (φ : SpatialTest ℝ) (e : Space)
    (F : Space → E) (hF : Continuous F) {M : ℝ} (hBd : ∀ x, ‖F x‖ ≤ M) :
    Tendsto
      (fun h : ℝ => ∫ x, (h⁻¹ * (φ (-(h • e) + x) - φ x)) • F x)
      (𝓝[≠] 0)
      (𝓝 (∫ x, (-(TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) x) • F x)) := by
  obtain ⟨D,hD,hDiff⟩ := compactTest_derivative_bound φ
  obtain ⟨S,hS,hSupp⟩ := compactTest_translatedDifference_support φ e
  let f (h : ℝ) (x : Space) := h⁻¹ • (φ (-(h • e) + x) - φ x)
  let B (x : Space) := S.indicator (fun _ => D * ‖e‖ * M) x
  have hDf : Differentiable ℝ (φ : Space → ℝ) := φ.contDiff.differentiable (by simp)
  have hNorm (h : ℝ) (hh : h ≠ 0) (x : Space) : ‖f h x‖ ≤ D * ‖e‖ := by
    have H := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := (univ : Set Space)) (fun a _ => hDf a)
      (fun a _ => hDiff a) convex_univ (mem_univ x) (mem_univ (-(h • e) + x))
    rw [add_sub_cancel_right,norm_neg,norm_smul] at H
    calc
      _ = ‖h⁻¹‖ * ‖φ (-(h • e) + x) - φ x‖ := norm_smul _ _
      _ ≤ ‖h⁻¹‖ * (D * (‖h‖ * ‖e‖)) := mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _ = _ := by
        rw [norm_inv, Real.norm_eq_abs]
        field_simp [abs_ne_zero.mpr hh]
  have hBconst : IntegrableOn (fun _ : Space => D * ‖e‖ * M) S (volume : Measure Space) :=
    integrableOn_const (hS.measure_lt_top (μ := (volume : Measure Space))).ne
  have hIB : Integrable B (volume : Measure Space) :=
    (integrable_indicator_iff hS.measurableSet).2 hBconst
  have hSmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Icc (-1 : ℝ) 1 ∧ h ≠ 0 := by
    have h : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h,self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with h hh h₀
    exact ⟨hh,h₀⟩
  change Tendsto (fun h : ℝ => ∫ x, f h x • F x) _ _
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hIB ?_
  · filter_upwards with h
    have hf : Continuous (f h) := by
      change Continuous (fun x : Space => h⁻¹ • (φ (-(h • e) + x) - φ x))
      exact (show Continuous (fun _ : Space => h⁻¹) from continuous_const).smul
        ((φ.contDiff.continuous.comp
        (show Continuous (fun x : Space => -(h • e) + x) from continuous_const.add continuous_id)).sub
          φ.contDiff.continuous)
    exact (hf.smul hF).aestronglyMeasurable
  · filter_upwards [hSmall] with h hh
    filter_upwards with x
    change ‖f h x • F x‖ ≤ S.indicator (fun _ => D * ‖e‖ * M) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,norm_smul]
      exact mul_le_mul (hNorm h hh.2 x) (hBd x) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))
    · simp [indicator_of_notMem hx,f,hSupp x hx h hh.1]
  · filter_upwards with x
    have hc : Continuous (fun c : ℝ => c • F x) := continuous_id.smul continuous_const
    exact (hc.tendsto _).comp (compactTest_translatedDifference_tendsto φ e x)

end ChaplyginBlowup
