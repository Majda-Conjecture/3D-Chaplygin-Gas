import ChaplyginBlowup.HardyEnergy
import ChaplyginBlowup.HomogeneousPotential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The three-dimensional Hardy inequality for homogeneous Sobolev potentials, with all norms taken with respect to Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Hardy
open Helmholtz

private theorem norm_sq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : Space → E} (hv : MemLp v 2 volume) :
    ‖hv.toLp v‖^2 = ∫ x, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  change ⟪hv.toLp v x, hv.toLp v x⟫ = ‖v x‖^2
  rw [hx, real_inner_self_eq_norm_sq]

private def quot (f : ScalarTest) (δ : ℝ) (x : Space) := f x / Real.sqrt (denominator δ x)

private theorem quot_mem (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) : MemLp (quot f δ) 2 volume := by
  have hd (x : Space) : 0 < denominator δ x := add_pos_of_nonneg_of_pos (sq_nonneg _) hδ
  have hc : Continuous (denominator δ) := (continuous_norm.pow 2).add continuous_const
  apply (f.continuous.div hc.sqrt (fun x => (Real.sqrt_pos.mpr (hd x)).ne')).memLp_of_hasCompactSupport
  simp only [div_eq_mul_inv]
  exact f.hasCompactSupport.mul_right

private theorem quotient_bound (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (quot f δ) 2 volume ≤ 2 * eLpNorm (gradient f) 2 volume := by
  let F := (quot_mem f hδ).toLp _
  let hG := gradient_memLp (μ := volume) f.contDiff f.hasCompactSupport
  let G := hG.toLp _
  have hF : ‖F‖^2 = ∫ x, (f x)^2 / denominator δ x := by
    rw [show ‖F‖^2 = _ from norm_sq_integral (quot_mem f hδ)]
    apply integral_congr_ae
    filter_upwards with x
    simp [quot, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt
      (show 0 ≤ denominator δ x from add_nonneg (sq_nonneg _) hδ.le)]
  have h := regularized_energy f hδ
  rw [← hF, ← norm_sq_integral hG] at h
  have hn : ‖F‖ ≤ 2 * ‖G‖ := by
    change ‖F‖^2 ≤ 4 * ‖G‖^2 at h
    nlinarith [norm_nonneg F, norm_nonneg G]
  have he := ENNReal.ofReal_le_ofReal hn
  rw [← Lp.enorm_toLp (quot_mem f hδ), ← Lp.enorm_toLp hG]
  change ‖F‖ₑ ≤ 2 * ‖G‖ₑ
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ofReal_norm] using he

/-- Letting the regularization parameter tend to zero gives Hardy's inequality with constant 2 for test functions. -/
theorem test_hardy (f : ScalarTest) :
    eLpNorm (fun x => f x / ‖x‖) 2 volume ≤ 2 * eLpNorm (gradient f) 2 volume := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ)) (f := fun n => quot f (δ n))
    (Eventually.of_forall (fun n => quotient_bound f (hd n))) (fun n => (quot_mem f (hd n)).1)
  filter_upwards [volume.ae_ne (0:Space)] with x hx
  have hdlim : Tendsto (fun n => denominator (δ n) x) atTop (𝓝 (‖x‖^2)) := by
    simpa [denominator] using (tendsto_const_nhds (x := ‖x‖^2)).add ht
  have hs : Tendsto (fun n => Real.sqrt (denominator (δ n) x)) atTop (𝓝 ‖x‖) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg x)] using
      (Real.continuous_sqrt.tendsto _).comp hdlim
  exact tendsto_const_nhds.div hs (norm_ne_zero_iff.mpr hx)

/-- Extract an almost everywhere convergent subsequence from the L⁶ approximation to extend Hardy's inequality to the homogeneous Sobolev space. -/
theorem homogeneous_hardy {u : Potential} {G : Fields (volume : Measure Space)}
    (hp : (u,G) ∈ homogeneousSpace volume) :
    eLpNorm (fun x => u x / ‖x‖) 2 volume ≤ 2 * ‖G‖ₑ := by
  change (u,G) ∈ closure ((testValue.prod (testGradient volume)).range :
    Set (Potential × Fields (volume : Measure Space))) at hp
  obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp hp
  change ∀ n, ∃ φ : ScalarTest, (testValue φ, testGradient volume φ) = w n at hw
  choose f hf using hw
  have h : Tendsto (fun n => (testValue (f n), testGradient volume (f n))) atTop (𝓝 (u,G)) := by
    simpa only [hf] using hlim
  have hu : Tendsto (fun n => testValue (f n)) atTop (𝓝 u) := (continuous_fst.tendsto (u,G)).comp h
  have hG : Tendsto (fun n => testGradient volume (f n)) atTop (𝓝 G) := (continuous_snd.tendsto (u,G)).comp h
  obtain ⟨k,hk,hk₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let v (n : ℕ) (x : Space) := testValue (f (k n)) x / ‖x‖
  have hmeas (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    ((Lp.aestronglyMeasurable _).aemeasurable.div continuous_norm.aemeasurable).aestronglyMeasurable
  have hv : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (u x / ‖x‖)) := by
    filter_upwards [hk₁] with x hx
    exact hx.div_const _
  have hb (n : ℕ) : eLpNorm (v n) 2 volume ≤ 2 * ‖testGradient volume (f (k n))‖ₑ := by
    let φ := f (k n)
    have ha : (testValue φ : Space → ℝ) =ᵐ[volume] φ :=
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport : MemLp φ 6 volume).coeFn_toLp
    have he : v n =ᵐ[volume] (fun x => φ x / ‖x‖) := ha.mono (fun x hx => congrArg (· / ‖x‖) hx)
    rw [eLpNorm_congr_ae he, Lp.enorm_def, eLpNorm_congr_ae (testGradient_ae volume (f (k n)))]
    exact test_hardy φ
  have hc : Tendsto (fun n => 2 * ‖testGradient volume (f (k n))‖ₑ) atTop (𝓝 (2 * ‖G‖ₑ)) :=
    ((ENNReal.continuous_const_mul (a := 2) (by norm_num)).tendsto _).comp
      (hG.comp hk.tendsto_atTop).enorm
  calc
    _ ≤ atTop.liminf (fun n => eLpNorm (v n) 2 volume) := Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hv
    _ ≤ atTop.liminf (fun n => 2 * ‖testGradient volume (f (k n))‖ₑ) :=
      Filter.liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := hc.liminf_eq

end ChaplyginBlowup.Hardy
