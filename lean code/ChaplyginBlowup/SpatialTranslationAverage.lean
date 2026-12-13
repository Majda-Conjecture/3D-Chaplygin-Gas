import ChaplyginBlowup.SpatialDifferenceDerivative
import ChaplyginBlowup.SpaceTimeApproximation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Spatial smoothing by Bochner averaging of the genuine unitary translations. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem integrable_spatialAverage (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (u : HilbertSpatialL2 K) :
    Integrable (fun y => k y • translateSpatialL2 y u) volume :=
  (hk.smul (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport
    (hK.smul_right)

omit [CompleteSpace K] in
private theorem spatialAverage_norm_bound (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (u : HilbertSpatialL2 K) :
    ‖∫ y, k y • translateSpatialL2 y u‖ ≤ (∫ y, ‖k y‖) * ‖u‖ := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hk.integrable_of_hasCompactSupport hK).norm.mul_const _)
  filter_upwards with y
  rw [norm_smul, (translateSpatialL2 y).norm_map]

/-- A compactly supported continuous kernel acts on the actual spatial Hilbert space. -/
def spatialTranslationAverage (k : Space → ℝ) (hk : Continuous k) (hK : HasCompactSupport k) :
    HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ y, k y • translateSpatialL2 y u
      map_add' := fun u v => by
        simp_rw [map_add,smul_add]
        exact integral_add (integrable_spatialAverage k hk hK u) (integrable_spatialAverage k hk hK v)
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        simp_rw [map_smul, smul_comm (k _) c]
        exact integral_smul c (fun y => k y • translateSpatialL2 y u) }
    (∫ y, ‖k y‖) (spatialAverage_norm_bound k hk hK)

omit [CompleteSpace K] in
theorem spatialTranslationAverage_apply (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (u : HilbertSpatialL2 K) :
    spatialTranslationAverage k hk hK u = ∫ y, k y • translateSpatialL2 y u := rfl

omit [CompleteSpace K] in
theorem spatialTranslationAverage_norm_le (k : Space → ℝ) (hk : Continuous k) (hK : HasCompactSupport k) :
    ‖spatialTranslationAverage (K := K) k hk hK‖ ≤ ∫ y, ‖k y‖ :=
  opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) (spatialAverage_norm_bound k hk hK)

set_option maxHeartbeats 850000 in
/-- Any closed constraint projection commuting with translations also commutes with this average. -/
theorem spatialTranslationAverage_commute (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (P : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (hP : ∀ d u, P (translateSpatialL2 d u) = translateSpatialL2 d (P u))
    (u : HilbertSpatialL2 K) :
    P (spatialTranslationAverage k hk hK u) = spatialTranslationAverage k hk hK (P u) := by
  rw [spatialTranslationAverage_apply,spatialTranslationAverage_apply,
    ← P.integral_comp_comm (integrable_spatialAverage k hk hK u)]
  congr 1
  funext d
  rw [map_smul,hP]

theorem spatialTranslationAverage_translate (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (d : Space) (u : HilbertSpatialL2 K) :
    translateSpatialL2 d (spatialTranslationAverage k hk hK u) =
      spatialTranslationAverage k hk hK (translateSpatialL2 d u) := by
  exact spatialTranslationAverage_commute k hk hK (translateSpatialL2 (E := K) d).toLinearIsometry.toContinuousLinearMap
    (fun x f => by
      change translateSpatialL2 d (translateSpatialL2 x f) =
        translateSpatialL2 x (translateSpatialL2 d f)
      rw [translateSpatialL2_add,translateSpatialL2_add,add_comm d x]) u

set_option maxHeartbeats 900000 in
/-- An even kernel gives a self-adjoint smoothing operator. -/
theorem spatialTranslationAverage_inner (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (he : ∀ x, k (-x) = k x) (u v : HilbertSpatialL2 K) :
    ⟪spatialTranslationAverage k hk hK u,v⟫ = ⟪u,spatialTranslationAverage k hk hK v⟫ := by
  rw [real_inner_comm,spatialTranslationAverage_apply,spatialTranslationAverage_apply]
  change (innerSL ℝ v) (∫ x, k x • translateSpatialL2 x u) =
    (innerSL ℝ u) (∫ x, k x • translateSpatialL2 x v)
  rw [← (innerSL ℝ v).integral_comp_comm (integrable_spatialAverage k hk hK u),
    ← (innerSL ℝ u).integral_comp_comm (integrable_spatialAverage k hk hK v)]
  calc
    _ = ∫ x, ⟪u,k (-x) • translateSpatialL2 (-x) v⟫ := by
      congr 1
      funext x
      simp only [innerSL_apply_apply, real_inner_smul_right, he]
      congr 1
      rw [real_inner_comm (translateSpatialL2 x u) v]
      have h := (translateSpatialL2 x).inner_map_map u ((translateSpatialL2 x).symm v)
      rwa [(translateSpatialL2 x).apply_symm_apply,translateSpatialL2_inverse] at h
    _ = _ := integral_neg_eq_self (fun x : Space => ⟪u,k x • translateSpatialL2 x v⟫) volume

/-- The usual nonnegative, even mass-one kernel at radius tending to zero. -/
def spatialSmoothingBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨smoothingRadius n / 2,smoothingRadius n,half_pos (smoothingRadius_pos n),half_lt_self (smoothingRadius_pos n)⟩

def spatialSmoothingKernel (n : ℕ) := (spatialSmoothingBump n).normed (volume : Measure Space)

theorem spatialSmoothingKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (spatialSmoothingKernel n) :=
  (spatialSmoothingBump n).contDiff_normed

theorem spatialSmoothingKernel_support (n : ℕ) :
    Function.support (spatialSmoothingKernel n) ⊆ Metric.ball 0 (smoothingRadius n) :=
  (spatialSmoothingBump n).support_normed_eq.subset

theorem spatialSmoothingKernel_compact (n : ℕ) : HasCompactSupport (spatialSmoothingKernel n) :=
  (spatialSmoothingBump n).hasCompactSupport_normed

theorem spatialSmoothingKernel_nonneg (n : ℕ) (x : Space) : 0 ≤ spatialSmoothingKernel n x :=
  (spatialSmoothingBump n).nonneg_normed x

theorem spatialSmoothingKernel_even (n : ℕ) (x : Space) :
    spatialSmoothingKernel n (-x) = spatialSmoothingKernel n x := by
  simp only [spatialSmoothingKernel, ContDiffBump.normed_def, (spatialSmoothingBump n).neg x]

theorem spatialSmoothingKernel_mass (n : ℕ) : ∫ x, spatialSmoothingKernel n x = 1 :=
  (spatialSmoothingBump n).integral_normed

def spatialMollifier (n : ℕ) : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  spatialTranslationAverage (spatialSmoothingKernel n) (spatialSmoothingKernel_smooth n).continuous
    (spatialSmoothingKernel_compact n)

theorem spatialMollifier_norm_le (n : ℕ) : ‖spatialMollifier (K := K) n‖ ≤ 1 := by
  refine (spatialTranslationAverage_norm_le _ _ _).trans_eq ?_
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (spatialSmoothingKernel_nonneg n _)]
  exact spatialSmoothingKernel_mass n

set_option maxHeartbeats 1200000 in
theorem spatialMollifier_tendsto (u : HilbertSpatialL2 K) :
    Tendsto (fun n => spatialMollifier n u) atTop (𝓝 u) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hsmall : ∀ᶠ x in 𝓝 (0 : Space), ‖translateSpatialL2 x u-u‖ < ε / 2 := by
    have hc : Continuous (fun x : Space => ‖translateSpatialL2 x u-u‖) :=
      ((continuous_translateSpatialL2 u).sub continuous_const).norm
    have h := hc.continuousAt.eventually_lt continuousAt_const (show ‖translateSpatialL2 0 u-u‖ < ε / 2 by
      rw [translateSpatialL2_zero,sub_self,norm_zero]
      positivity)
    exact h
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 smoothingRadius_zero).2 δ hδ)
  refine ⟨N,fun n hn => ?_⟩
  let k := spatialSmoothingKernel n
  have hk := (spatialSmoothingKernel_smooth n).continuous
  have hK := spatialSmoothingKernel_compact n
  have hm : (∫ x, k x) = 1 := spatialSmoothingKernel_mass n
  have hRewrite : spatialMollifier n u - u = ∫ x, k x • (translateSpatialL2 x u - u) := by
    rw [show spatialMollifier n u = ∫ x, k x • translateSpatialL2 x u from rfl]
    simp_rw [smul_sub]
    rw [integral_sub (integrable_spatialAverage k hk hK u) ((hk.integrable_of_hasCompactSupport hK).smul_const u),
      integral_smul_const,hm, one_smul]
  rw [dist_eq_norm,hRewrite]
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← one_mul (ε / 2),← hm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hk.integrable_of_hasCompactSupport hK).mul_const _)
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (spatialSmoothingKernel_nonneg n x)]
  change k x * ‖translateSpatialL2 x u - u‖ ≤ k x * (ε / 2)
  by_cases hzero : k x = 0
  · rw [hzero,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (hball (Metric.ball_subset_ball (hN n hn).le (spatialSmoothingKernel_support n hzero))).le
      (spatialSmoothingKernel_nonneg n x)

end ChaplyginBlowup
