import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Density of smooth time tests supported strictly inside the time interval. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval Distributions Topology

namespace ChaplyginBlowup.TimeSobolev

private def timeMargin (T : ℝ) (n : ℕ) : ℝ := T / 4 * (1 / ((n : ℝ) + 1))

private theorem timeMargin_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < timeMargin T n := by
  unfold timeMargin
  positivity

private theorem timeMargin_le {T : ℝ} (hT : 0 < T) (n : ℕ) : timeMargin T n ≤ T / 4 := by
  unfold timeMargin
  have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T / 4)

private def timeInteriorBump {T : ℝ} (hT : 0 < T) (n : ℕ) : ContDiffBump (T / 2) :=
  ⟨T / 2 - timeMargin T n, T / 2 - timeMargin T n / 2,
    by linarith [timeMargin_le hT n], by linarith [timeMargin_pos hT n]⟩

private theorem timeInteriorBump_support {T : ℝ} (hT : 0 < T) (n : ℕ) :
    tsupport (timeInteriorBump hT n : ℝ → ℝ) ⊆ Ioo 0 T := by
  rw [(timeInteriorBump hT n).tsupport_eq]
  intro t ht
  have habs : |t - T / 2| ≤ T / 2 - timeMargin T n / 2 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, timeInteriorBump] using ht
  have h := abs_le.mp habs
  exact ⟨by linarith [h.1, timeMargin_pos hT n], by linarith [h.2, timeMargin_pos hT n]⟩

private theorem eventually_timeInteriorBump_eq_one {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ∀ᶠ n : ℕ in atTop, timeInteriorBump hT n t = 1 := by
  have hu : Tendsto (timeMargin T) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => T / 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := T / 4)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb : Tendsto (fun n => (timeInteriorBump hT n).rIn) atTop (𝓝 (T / 2)) := by
    simpa only [timeInteriorBump, sub_zero] using (tendsto_const_nhds (x := T / 2)).sub hu
  have hd : dist t (T / 2) < T / 2 := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [(tendsto_order.1 hb).1 _ hd] with n hn
  exact (timeInteriorBump hT n).one_of_mem_closedBall (Metric.mem_closedBall.mpr hn.le)

/-- A smooth time test of unit integral, supported strictly inside the slab. -/
theorem exists_timeTest_integral_one {T : ℝ} (hT : 0 < T) :
    ∃ χ : 𝓓(timeInterior T, ℝ), (∫ t, χ t) = 1 := by
  let b := timeInteriorBump hT 0
  have hSupp : tsupport (b.normed (volume : Measure ℝ)) ⊆ Ioo 0 T := by
    rw [b.tsupport_normed_eq, ← b.tsupport_eq]
    exact timeInteriorBump_support hT 0
  let χ : 𝓓(timeInterior T, ℝ) :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hSupp⟩
  exact ⟨χ, b.integral_normed⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def cutTimeTest {T : ℝ} (hT : 0 < T) {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    𝓓(timeInterior T, E) := by
  let χ := timeInteriorBump hT n
  let f (t : ℝ) := χ t • g t
  have hSub : tsupport f ⊆ tsupport (χ : ℝ → ℝ) := by
    apply closure_mono
    intro t ht
    exact fun h => ht (by simp [f, h])
  exact ⟨f, χ.contDiff.smul hg, χ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) hSub, hSub.trans (timeInteriorBump_support hT n)⟩

set_option maxHeartbeats 900000 in
/-- The genuine (L²) time space has a dense subspace of compact smooth tests
vanishing near both endpoints. -/
theorem denseRange_timeTest_values {T : ℝ} (hT : 0 < T) :
    DenseRange (fun ψ : 𝓓(timeInterior T, E) => (testGraph T ψ).fst) := by
  let μ := timeMeasure T
  let R := Set.range (fun ψ : 𝓓(timeInterior T, E) => (testGraph T ψ).fst)
  let S := {u : TimeL2 T E | ∃ g : ℝ → E, (u : ℝ → E) =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top
  intro u
  change u ∈ closure R
  apply closure_minimal (s := S) _ isClosed_closure (hS u)
  intro v hv
  obtain ⟨g, hG, _, hg⟩ := hv
  let G (n : ℕ) (t : ℝ) := timeInteriorBump hT n t • g t
  let ε (n : ℕ) (t : ℝ) := ‖G n t - g t‖ ^ 2
  let vₙ (n : ℕ) := (testGraph T (cutTimeTest hT hg n)).fst
  have hG₂ : MemLp g 2 μ := (memLp_congr_ae hG).mp (Lp.memLp v)
  have hI : Integrable (fun t => ‖g t‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hG₂.1).mp hG₂
  have hAE : ∀ᵐ t ∂μ, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hL : Tendsto (fun n => ∫ t, ε n t ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖ ^ 2) ?_ hI ?_ ?_
    · intro n
      exact (((((timeInteriorBump hT n).continuous.smul hg.continuous).sub
        hg.continuous).norm).pow 2).aestronglyMeasurable
    · intro n
      filter_upwards with t
      have hunit : |timeInteriorBump hT n t - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [(timeInteriorBump hT n).nonneg' t], by linarith [(timeInteriorBump hT n).le_one (x := t)]⟩
      have he : G n t - g t = (timeInteriorBump hT n t - 1) • g t := by
        change timeInteriorBump hT n t • g t - g t = _
        rw [sub_smul, one_smul]
      change ‖‖G n t - g t‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _), he, norm_smul, Real.norm_eq_abs]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).2
        ((mul_le_mul_of_nonneg_right hunit (norm_nonneg _)).trans_eq (one_mul _))
    · filter_upwards [hAE] with t ht
      have hev : (fun n => ε n t) =ᶠ[atTop] (fun _ => 0) := by
        filter_upwards [eventually_timeInteriorBump_eq_one hT ht] with n hn
        simp [ε, G, hn]
      exact tendsto_const_nhds.congr' hev.symm
  have hEq (n : ℕ) : ‖vₙ n - v‖ ^ 2 = ∫ t, ε n t ∂μ := by
    have hrep : ((vₙ n - v : TimeL2 T E) : ℝ → E) =ᵐ[μ] fun t => G n t - g t := by
      filter_upwards [Lp.coeFn_sub (vₙ n) v,
        smoothGraph_fst_ae T (testPath T (cutTimeTest hT hg n)), hG] with t ht hcut hg'
      change vₙ n t = G n t at hcut
      change (vₙ n - v) t = vₙ n t - v t at ht
      rw [ht, hcut, hg']
    simpa only [intervalIntegral.integral_of_le hT.le] using timeL2_norm_sq_of_ae hT.le hrep
  have hSq : Tendsto (fun n => ‖vₙ n - v‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hEq] using hL
  have hvLim : Tendsto vₙ atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, dist_eq_norm, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero]
      using (Real.continuous_sqrt.tendsto 0).comp hSq
  exact mem_closure_of_tendsto hvLim (Eventually.of_forall fun n => ⟨cutTimeTest hT hg n, rfl⟩)

end ChaplyginBlowup.TimeSobolev
