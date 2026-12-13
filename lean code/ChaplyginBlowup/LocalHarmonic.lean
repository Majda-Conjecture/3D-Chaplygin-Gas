import ChaplyginBlowup.LocalizedPoisson
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A localized Newtonian potential and smooth averaging give a pointwise bound in the unit ball in terms of the L² norm of a distributional solution. -/
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped RealInnerProductSpace Topology Laplacian ContDiff Convolution

namespace ChaplyginBlowup.LocalHarmonic
open Newtonian Helmholtz

def WeaklyHarmonicOn (U : Set Space) (f : Space → ℝ) : Prop :=
  ∀ φ : ScalarTest, tsupport (φ : Space → ℝ) ⊆ U → (∫ x, f x * Δ (φ : Space → ℝ) x) = 0

private theorem l2_pairing {f g : Space → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x) ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  let F := hf.toLp f
  let G := hg.toLp g
  have he : (∫ x, f x * g x) = ⟪F,G⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change _ = G x * F x
    rw [show G x = g x from hy, show F x = f x from hx, mul_comm]
  calc
    _ = _ := he
    _ ≤ ‖F‖ * ‖G‖ := real_inner_le_norm _ _
    _ = _ := by simp only [F, G, Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable,
      toReal_eLpNorm hg.aestronglyMeasurable]

def interiorConstant : ℝ := lpNorm cutoffEnvelope 2 volume

theorem unit_test_bound (f : Space → ℝ) (hf : MemLp f 2 volume)
    (hh : WeaklyHarmonicOn (ball 0 1) f) (φ : ScalarTest)
    (hs : tsupport (φ : Space → ℝ) ⊆ closedBall (0 : Space) (1/8)) :
    |∫ x, f x * φ x| ≤ (lpNorm f 2 volume * interiorConstant) * ∫ y, |φ y| := by
  have hi (ψ : ScalarTest) : Integrable (fun x => f x * ψ x) :=
    hf.integrable_mul (ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport)
  have hz := hh (localizedPoisson φ) ((localizedPoisson_support φ).trans
    (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1)))
  have he : (∫ x, f x * cutoffError φ x) = -(∫ x, f x * φ x) := by
    change (∫ x, f x * (laplacianTest (localizedPoisson φ) x - φ x)) = _
    simp_rw [mul_sub]
    rw [integral_sub (hi _) (hi _)]
    simp only [laplacianTest_apply, hz, zero_sub]
  let m := ∫ y, |φ y|
  have hm : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have hfa : MemLp (fun x => |f x|) 2 volume := hf.norm
  have hprod := hfa.integrable_mul cutoffEnvelope_memLp
  have hnorm : lpNorm (fun x => |f x|) 2 volume = lpNorm f 2 volume := by
    change lpNorm (fun x => ‖f x‖) 2 volume = _
    rw [← toReal_eLpNorm hf.norm.aestronglyMeasurable, ← toReal_eLpNorm hf.aestronglyMeasurable,
      eLpNorm_norm]
  calc
    _ = |∫ x, f x * cutoffError φ x| := by rw [he, abs_neg]
    _ ≤ ∫ x, (|f x| * cutoffEnvelope x) * m := by
      rw [← Real.norm_eq_abs (∫ x, f x * cutoffError φ x)]
      apply norm_integral_le_of_norm_le (hprod.mul_const m)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Pi.mul_apply, mul_assoc]
      exact mul_le_mul_of_nonneg_left (cutoffError_bound φ hs x) (abs_nonneg _)
    _ = (∫ x, |f x| * cutoffEnvelope x) * m := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ((l2_pairing hfa cutoffEnvelope_memLp).trans_eq
      (by rw [hnorm]; rfl)) hm

private def bump (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := (1/32 : ℝ) * (1/((n:ℝ)+1))
  rOut := (1/16 : ℝ) * (1/((n:ℝ)+1))
  rIn_pos := by positivity
  rIn_lt_rOut := mul_lt_mul_of_pos_right (by norm_num) (by positivity)

private def bumpTest (n : ℕ) : ScalarTest :=
  ⟨(bump n).normed volume, (bump n).contDiff_normed, (bump n).hasCompactSupport_normed,
    fun _ _ => trivial⟩

private theorem bump_radius (n : ℕ) : (bump n).rOut ≤ 1/16 := by
  change (1/16 : ℝ) * (1/((n:ℝ)+1)) ≤ _
  apply mul_le_of_le_one_right (by norm_num)
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem reflected_support {x : Space} (hx : ‖x‖ ≤ 1/16) (n : ℕ) :
    tsupport (reflected (bumpTest n) x : Space → ℝ) ⊆ closedBall 0 (1/8) := by
  intro y hy
  have hsub := tsupport_comp_subset_preimage ((bump n).normed (volume : Measure Space))
    (continuous_const.sub continuous_id) hy
  change x-y ∈ tsupport ((bump n).normed (volume : Measure Space)) at hsub
  rw [(bump n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hsub
  rw [mem_closedBall, dist_zero_right]
  have htri : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
  linarith [bump_radius n]

private theorem mass_reflected (x : Space) (n : ℕ) :
    (∫ y, |reflected (bumpTest n) x y|) = 1 := by
  change (∫ y, |(bump n).normed (volume : Measure Space) (x-y)|) = 1
  simp_rw [abs_of_nonneg ((bump n).nonneg_normed _)]
  rw [integral_sub_left_eq_self, (bump n).integral_normed]

theorem unit_ae_bound (f : Space → ℝ) (hf : MemLp f 2 volume)
    (hh : WeaklyHarmonicOn (ball 0 1) f) :
    ∀ᵐ x ∂volume, ‖x‖ ≤ 1/16 → |f x| ≤ lpNorm f 2 volume * interiorConstant := by
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝 (0 : ℝ)) := by
    simpa only [bump, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/16 : ℝ)
  have hr : ∀ n, (bump n).rOut ≤ 2 * (bump n).rIn := by
    intro n
    change (1/16 : ℝ) * _ ≤ 2 * ((1/32 : ℝ) * _)
    exact le_of_eq (by ring)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht
    (Eventually.of_forall hr) (hf.locallyIntegrable (by norm_num))] with x hlim
  intro hx
  apply le_of_tendsto hlim.abs (Eventually.of_forall fun n => ?_)
  rw [convolution_eq_swap]
  have h := unit_test_bound f hf hh _ (reflected_support hx n)
  rw [mass_reflected, mul_one] at h
  change |∫ y, (bump n).normed volume (x-y) * f y| ≤ _
  change |∫ y, f y * (bump n).normed volume (x-y)| ≤ _ at h
  simpa only [mul_comm (f _)] using h

end ChaplyginBlowup.LocalHarmonic
