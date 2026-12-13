import ChaplyginBlowup.SpaceTimeTestApproximation
import ChaplyginBlowup.SymmetricPhysicalTesting
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! First-order weak balance identities hold for compact (C^1) tests
when the physical fields are locally integrable. Only the test function
is approximated. -/

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

private theorem balanceTest_eq_apply {u b ψ : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hψ : ContDiff ℝ 1 ψ) (z : SpaceTime) :
    balanceTest u A b ψ z =
      u z*fderiv ℝ ψ z (1,0)-fderiv ℝ ψ z (0,A z)+b z*ψ z := by
  rw [balanceTest,timePartial,real_inner_comm (spatialGradient ψ z) (A z),
    spatialGradient_inner (hψ.differentiable one_ne_zero z)]

private theorem balanceTest_eq_zero_outside {u b ψ : SpaceTime → ℝ} {A : SpaceTime → Space}
    {K : Set SpaceTime} (hψ : tsupport ψ ⊆ K) {z : SpaceTime} (hz : z ∉ K) :
    balanceTest u A b ψ z = 0 := by
  have hNot : z ∉ tsupport ψ := fun h => hz (hψ h)
  simp [balanceTest,timePartial,spatialGradient,fderiv_of_notMem_tsupport ℝ hNot,
    image_eq_zero_of_notMem_tsupport hNot]

private theorem balanceTest_bound {u b ψ : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hψ : ContDiff ℝ 1 ψ) {C : ℝ} {z : SpaceTime} (hVal : ‖ψ z‖ ≤ C)
    (hDer : ‖fderiv ℝ ψ z‖ ≤ C) :
    ‖balanceTest u A b ψ z‖ ≤ C*(‖u z‖+‖A z‖+‖b z‖) := by
  let D := fderiv ℝ ψ z
  have h1 : ‖D (1,0)‖ ≤ C := (D.le_opNorm (1,0)).trans (by simpa using hDer)
  have hA : ‖D (0,A z)‖ ≤ C*‖A z‖ :=
    (D.le_opNorm (0,A z)).trans (by simpa using mul_le_mul_of_nonneg_right hDer (norm_nonneg (A z)))
  rw [balanceTest_eq_apply hψ]
  change ‖u z*D (1,0)-D (0,A z)+b z*ψ z‖ ≤ _
  calc
    _ ≤ ‖u z*D (1,0)‖+‖D (0,A z)‖+‖b z*ψ z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖u z‖*C+C*‖A z‖+‖b z‖*C := by
      simp only [norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hA)
        (mul_le_mul_of_nonneg_left hVal (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 6200000 in
theorem WeakBalanceOn.test_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {u b : SpaceTime → ℝ} {A : SpaceTime → Space} (h : WeakBalanceOn I u A b)
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hA : LocallyIntegrableOn A (Prod.fst ⁻¹' I) volume)
    (hb : LocallyIntegrableOn b (Prod.fst ⁻¹' I) volume)
    {φ : SpaceTime → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
    (hIφ : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    Integrable (balanceTest u A b φ) volume ∧ ∫ z, balanceTest u A b φ z = 0 := by
  obtain ⟨K,ψ,C,hKc,hKI,hφK,hC,hψ,hBound,hVal,hDer⟩ :=
    exists_smoothTest_approximation_one (hI.preimage continuous_fst) hφ hK hIφ
  let μ := (volume : Measure SpaceTime).restrict K
  let B (z : SpaceTime) := C*(‖u z‖+‖A z‖+‖b z‖)
  have huK : Integrable u μ := hu.integrableOn_compact_subset hKI hKc
  have hAK : Integrable A μ := hA.integrableOn_compact_subset hKI hKc
  have hbK : Integrable b μ := hb.integrableOn_compact_subset hKI hKc
  have hIntB : Integrable B μ := ((huK.norm.add hAK.norm).add hbK.norm).const_mul C
  have hMeas (F : SpaceTime → ℝ) (hF : ContDiff ℝ 1 F) :
      AEStronglyMeasurable (balanceTest u A b F) μ := by
    have hFormula : balanceTest u A b F = fun z =>
        u z*fderiv ℝ F z (1,0)-fderiv ℝ F z (0,A z)+b z*F z :=
      funext (balanceTest_eq_apply hF)
    rw [hFormula]
    have hfd := (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := μ)
    have hEval : Continuous (fun p : (SpaceTime →L[ℝ] ℝ) × SpaceTime => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hVec : AEStronglyMeasurable (fun z => ((0:ℝ),A z)) μ :=
      aestronglyMeasurable_const.prodMk hAK.aestronglyMeasurable
    exact ((huK.aestronglyMeasurable.mul
      (hEval.comp_aestronglyMeasurable (hfd.prodMk aestronglyMeasurable_const))).sub
      (hEval.comp_aestronglyMeasurable (hfd.prodMk hVec))).add
      (hbK.aestronglyMeasurable.mul hF.continuous.aestronglyMeasurable)
  have hLimit (z : SpaceTime) : Tendsto (fun n => balanceTest u A b (ψ n) z) atTop
      (𝓝 (balanceTest u A b φ z)) := by
    have hE (d : SpaceTime) : Tendsto (fun n => fderiv ℝ (ψ n) z d) atTop (𝓝 (fderiv ℝ φ z d)) :=
      ((ContinuousLinearMap.apply ℝ ℝ d).continuous.tendsto _).comp (hDer z)
    have hRule (n : ℕ) := balanceTest_eq_apply (u := u) (A := A) (b := b)
      ((hψ n).1.of_le (by simp)) z
    simp only [hRule,balanceTest_eq_apply hφ]
    exact ((tendsto_const_nhds.mul (hE (1,0))).sub (hE (0,A z))).add
      (tendsto_const_nhds.mul (hVal z))
  have hBd (n : ℕ) (z : SpaceTime) : ‖balanceTest u A b (ψ n) z‖ ≤ B z :=
    balanceTest_bound ((hψ n).1.of_le (by simp)) (hBound n z).1 (hBound n z).2
  have hL := tendsto_integral_of_dominated_convergence (μ := μ) B
    (fun n => hMeas (ψ n) ((hψ n).1.of_le (by simp))) hIntB
    (fun n => Eventually.of_forall (hBd n)) (Eventually.of_forall hLimit)
  have hInd (F : SpaceTime → ℝ) (hF : tsupport F ⊆ K) :
      K.indicator (balanceTest u A b F) = balanceTest u A b F := by
    ext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz,balanceTest_eq_zero_outside hF hz]
  have hZero (n : ℕ) : ∫ z, balanceTest u A b (ψ n) z ∂μ = 0 := by
    rw [← integral_indicator hKc.measurableSet,hInd _ (hψ n).2]
    exact (h (ψ n) (hψ n).1 (hKc.of_isClosed_subset (isClosed_tsupport _) (hψ n).2)
      ((hψ n).2.trans hKI)).2
  have hIntegrable : Integrable (balanceTest u A b φ) μ :=
    hIntB.mono' (hMeas φ hφ) (Eventually.of_forall fun z =>
      le_of_tendsto (hLimit z).norm (Eventually.of_forall (fun n => hBd n z)))
  refine ⟨?_,?_⟩
  · rw [← hInd φ hφK,integrable_indicator_iff hKc.measurableSet]
    exact hIntegrable
  · rw [← hInd φ hφK,integral_indicator hKc.measurableSet]
    simp only [hZero] at hL
    have hConst : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact tendsto_nhds_unique hL hConst

set_option maxHeartbeats 5000000 in
theorem WeakBalanceOn.mul_coefficient_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {u b a : SpaceTime → ℝ} {A : SpaceTime → Space} (h : WeakBalanceOn I u A b)
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume)
    (hA : LocallyIntegrableOn A (Prod.fst ⁻¹' I) volume)
    (hb : LocallyIntegrableOn b (Prod.fst ⁻¹' I) volume)
    (ha : ContDiffOn ℝ 1 a (Prod.fst ⁻¹' I)) :
    WeakBalanceOn I (fun z => a z*u z) (fun z => a z • A z)
      (fun z => a z*b z+timePartial a z*u z-⟪spatialGradient a z,A z⟫) := by
  intro φ hφ hK hSupp
  let O : Set SpaceTime := Prod.fst ⁻¹' I
  let ψ (z : SpaceTime) := a z*φ z
  have hO : IsOpen O := hI.preimage continuous_fst
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hψ : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.mpr (fun z => by
    by_cases hz : z ∈ O
    · exact (ha.contDiffAt (hO.mem_nhds hz)).mul hφ₁.contDiffAt
    · have hNot : z ∉ tsupport φ := fun hz' => hz (hSupp hz')
      have hφ₀ : φ =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hNot
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hφ₀.mono (fun w hw => ?_))
      change a w*φ w = 0
      change φ w = 0 at hw
      rw [hw,mul_zero])
  have hψS : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_right
  have hWeak := h.test_contDiffOne hI hu hA hb hψ
    (hK.of_isClosed_subset (isClosed_tsupport _) hψS) (hψS.trans hSupp)
  have hEq : balanceTest u A b ψ =
      balanceTest (fun z => a z*u z) (fun z => a z • A z)
        (fun z => a z*b z+timePartial a z*u z-⟪spatialGradient a z,A z⟫) φ := by
    funext z
    by_cases hz : z ∈ O
    · have hda := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
      have hdφ := hφ₁.differentiable one_ne_zero z
      have hD : fderiv ℝ ψ z = a z • fderiv ℝ φ z+φ z • fderiv ℝ a z := fderiv_fun_mul hda hdφ
      rw [balanceTest_eq_apply hψ,balanceTest_eq_apply hφ₁,hD,spatialGradient_inner hda]
      have hs : ((0,a z • A z) : SpaceTime) = a z • ((0,A z) : SpaceTime) := by simp
      rw [hs,map_smul]
      simp only [timePartial,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ψ]
      ring
    · rw [balanceTest_eq_zero_outside (hψS.trans hSupp) hz,
        balanceTest_eq_zero_outside hSupp hz]
  rwa [hEq] at hWeak

/-- A square-integrable physical slab field is locally integrable on the
open slab, with respect to the ordinary ambient volume used by the tests. -/
theorem locallyIntegrableOn_openSlab_of_memLp {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {u : SpaceTime → E}
    (hu : MemLp u 2 ((TimeSobolev.timeMeasure T).prod (volume : Measure Space))) :
    LocallyIntegrableOn u (Prod.fst ⁻¹' Ioo 0 T) volume := by
  intro z hz
  let S : Set SpaceTime := Prod.fst ⁻¹' Ioo (0:ℝ) T
  let K := S ∩ closedBall z 1
  have hKn : K ∈ 𝓝[S] z :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z zero_lt_one))
  refine ⟨K,hKn,?_⟩
  have hSub : K ⊆ Prod.fst ⁻¹' Ioc 0 T :=
    fun w hw => ⟨hw.1.1,hw.1.2.le⟩
  have hMeasure : (volume : Measure SpaceTime).restrict K ≤
      (TimeSobolev.timeMeasure T).prod (volume : Measure Space) := by
    rw [timeSlab_prod_eq_restrict]
    exact Measure.restrict_mono hSub le_rfl
  let _ : IsFiniteMeasure ((volume : Measure SpaceTime).restrict K) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt (isCompact_closedBall z 1).measure_lt_top⟩
  exact (hu.mono_measure hMeasure).integrable (by norm_num)

end ChaplyginBlowup.Acoustic
