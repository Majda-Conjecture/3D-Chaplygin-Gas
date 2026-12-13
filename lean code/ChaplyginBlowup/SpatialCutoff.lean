/- The transition and cube estimates are adapted from OpenAI, NavierStokesAndEuler,
Euler/EulerProof.lean, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
Licensed under Apache-2.0. See ThirdParty/OpenAI-LICENSE.txt. -/
import ChaplyginBlowup.Equation
import ChaplyginBlowup.AngleBump
import ChaplyginBlowup.SeedRadialBaseCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The spatial cutoff χ₀ equals one on the ball of radius 1/4 and has closed support contained in the open ball of radius 1/2. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
open ChaplyginBlowup.GevreyCutoff

namespace ChaplyginBlowup.SpatialCutoff

/-- Positive integral used to normalize the smooth transition. -/
def bumpMass : ℝ := ∫ t in (-1 : ℝ)..1, rawBump t

theorem bumpMass_pos : 0 < bumpMass := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (rawBump_contDiff.continuous.intervalIntegrable _ _)
  · intro x hx
    apply mul_pos <;> apply expNegInvGlue.pos_of_pos <;> linarith [hx.1, hx.2]
  · norm_num

/-- Smooth monotone transition from zero to one, with explicit Gevrey bounds. -/
def transition (x : ℝ) : ℝ := (∫ t in (-1 : ℝ)..x, rawBump t) / bumpMass

theorem transition_hasDerivAt (x : ℝ) :
    HasDerivAt transition (rawBump x / bumpMass) x := by
  have hc := rawBump_contDiff.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const bumpMass

theorem transition_deriv : deriv transition = fun x => rawBump x / bumpMass :=
  funext (fun x => (transition_hasDerivAt x).deriv)

theorem transition_contDiff : ContDiff ℝ ∞ transition := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x => (transition_hasDerivAt x).differentiableAt,
    transition_deriv ▸ rawBump_contDiff.div_const bumpMass⟩

theorem rawBump_eq_zero_of_le (x : ℝ) (hx : x ≤ -1) : rawBump x = 0 := by
  simp [rawBump, expNegInvGlue.zero_of_nonpos (show x + 1 ≤ 0 by linarith)]

theorem rawBump_eq_zero_of_ge (x : ℝ) (hx : 1 ≤ x) : rawBump x = 0 := by
  simp [rawBump, expNegInvGlue.zero_of_nonpos (show 1 - x ≤ 0 by linarith)]

theorem transition_zero_of_le (x : ℝ) (hx : x ≤ -1) : transition x = 0 := by
  have hi : (∫ t in x..(-1 : ℝ), rawBump t) = 0 := by
    calc
      _ = ∫ t in x..(-1 : ℝ), (0 : ℝ) := intervalIntegral.integral_congr (fun t ht =>
        rawBump_eq_zero_of_le t (((uIcc_of_le hx) ▸ ht).2))
      _ = 0 := by simp
  unfold transition
  rw [intervalIntegral.integral_symm, hi]
  simp

theorem transition_one_of_ge (x : ℝ) (hx : 1 ≤ x) : transition x = 1 := by
  have hi : (∫ t in (1 : ℝ)..x, rawBump t) = 0 := by
    calc
      _ = ∫ t in (1 : ℝ)..x, (0 : ℝ) := intervalIntegral.integral_congr (fun t ht =>
        rawBump_eq_zero_of_ge t (((uIcc_of_le hx) ▸ ht).1))
      _ = 0 := by simp
  unfold transition
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rawBump_contDiff.continuous.intervalIntegrable (-1) 1)
    (rawBump_contDiff.continuous.intervalIntegrable 1 x), hi, add_zero]
  exact div_self bumpMass_pos.ne'

theorem transition_monotone : Monotone transition := by
  apply monotone_of_deriv_nonneg (fun x => (transition_hasDerivAt x).differentiableAt)
  intro x
  rw [transition_deriv]
  exact div_nonneg (rawBump_nonneg x) bumpMass_pos.le

theorem transition_mem_unitInterval (x : ℝ) : transition x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · by_cases hx : x ≤ -1
    · rw [transition_zero_of_le x hx]
    · have h := transition_monotone (le_of_lt (lt_of_not_ge hx))
      rwa [transition_zero_of_le (-1) le_rfl] at h
  · by_cases hx : 1 ≤ x
    · rw [transition_one_of_ge x hx]
    · have h := transition_monotone (le_of_lt (lt_of_not_ge hx))
      rwa [transition_one_of_ge 1 le_rfl] at h

theorem transition_gevrey : GevreyTwo transition := by
  refine ⟨transition_contDiff, 1 + bumpMass⁻¹, 32, by positivity [bumpMass_pos], by norm_num, ?_⟩
  intro n x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    rw [abs_of_nonneg (transition_mem_unitInterval x).1]
    linarith [(transition_mem_unitInterval x).2, inv_nonneg.mpr bumpMass_pos.le]
  | succ n =>
    rw [iteratedDeriv_succ', transition_deriv]
    simp_rw [div_eq_mul_inv, iteratedDeriv_mul_const_field, abs_mul, abs_inv, abs_of_pos bumpMass_pos]
    have hfac : (n.factorial : ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    calc
      _ ≤ (32^n * (n.factorial : ℝ)^2) * bumpMass⁻¹ :=
        mul_le_mul_of_nonneg_right (rawBump_gevrey n x) (inv_nonneg.mpr bumpMass_pos.le)
      _ = bumpMass⁻¹ * 32^n * (n.factorial : ℝ)^2 := by ring
      _ ≤ _ := by gcongr <;> first | positivity [bumpMass_pos] | norm_num

def window (t : ℝ) : ℝ := transition (17 + 16*t) * transition (17 - 16*t)

theorem window_even (t : ℝ) : window (-t) = window t := by
  simp [window, sub_eq_add_neg, mul_comm]

theorem window_range (t : ℝ) : window t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha, ha'⟩ := transition_mem_unitInterval (17+16*t)
  obtain ⟨hb, hb'⟩ := transition_mem_unitInterval (17-16*t)
  exact ⟨mul_nonneg ha hb, (mul_le_mul ha' hb' hb zero_le_one).trans_eq (one_mul _)⟩

theorem window_one (t : ℝ) (ht : |t| ≤ 1) : window t = 1 := by
  have ht' := abs_le.mp ht
  simp [window, transition_one_of_ge _ (show 1 ≤ 17 + 16*t by linarith),
    transition_one_of_ge _ (show 1 ≤ 17 - 16*t by linarith)]

theorem window_zero (t : ℝ) (ht : 9/8 ≤ |t|) : window t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [window, transition_zero_of_le _ (show 17-16*t ≤ -1 by linarith)]
  · simp [window, transition_zero_of_le _ (show 17+16*t ≤ -1 by linarith)]

theorem window_gevrey : GevreyTwo window := by
  let L := (16 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h := (transition_gevrey.affine L 17).mul (transition_gevrey.affine (-L) 17)
  have he : window = (fun y => transition (L y + 17) * transition ((-L) y + 17)) := by
    funext y
    simp [window, L, add_comm, sub_eq_add_neg]
  rw [he]
  exact h

/-- The packet envelope is the radial cutoff at the two manuscript radii. -/
def χ₀ (x : Space) : ℝ :=
  Seed.seedCutoffStep ((‖x‖^2-(1/4:ℝ)^2)/((3/8:ℝ)^2-(1/4:ℝ)^2))

theorem cutoff_gevrey : GevreyTwo χ₀ := by
  let L : ℝ →L[ℝ] ℝ := (64/5:ℝ) • ContinuousLinearMap.id ℝ ℝ
  let F (s : ℝ) := Seed.seedCutoffStep (L s+12)
  have hF : GevreyTwo F := Seed.seedCutoffStep_gevrey.affine L 12
  have hFar (s : ℝ) (hs : 3 ≤ s) : F s = 0 := by
    apply Seed.seedCutoffStep_zero
    change 1 ≤ (64/5:ℝ)*s+12
    linarith only [hs]
  have he : χ₀ = fun x : Space => F (‖x‖^2-1) := by
    funext x
    apply congrArg Seed.seedCutoffStep
    change (‖x‖^2-(1/4:ℝ)^2)/((3/8:ℝ)^2-(1/4:ℝ)^2) = (64/5:ℝ)*(‖x‖^2-1)+12
    ring
  rw [he]
  exact Seed.gevrey_two_of_radial_argument hF hFar

theorem cutoff_even (x : Space) : χ₀ (-x) = χ₀ x := by simp only [χ₀,norm_neg]

theorem cutoff_range (x : Space) : χ₀ x ∈ Icc (0:ℝ) 1 := Seed.seedCutoffStep_range _

theorem cutoff_one {x : Space} (hx : ‖x‖ ≤ 1/4) : χ₀ x = 1 := by
  apply Seed.seedCutoffStep_one
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2)) (by norm_num)

theorem cutoff_zero {x : Space} (hx : 3/8 ≤ ‖x‖) : χ₀ x = 0 := by
  apply Seed.seedCutoffStep_zero
  have hSq : (3/8:ℝ)^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (by norm_num) hx 2
  exact (le_div_iff₀ (by norm_num)).mpr (by linarith only [hSq])

theorem cube_closed (r : ℝ) : IsClosed (({x : Space | ∀ i, |x i| ≤ r})) := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.abs) continuous_const

theorem norm_sq_le_of_mem_cube (r : ℝ) (hr : 0 ≤ r) (x : Space) (hx : x ∈ ({x : Space | ∀ i, |x i| ≤ r})) :
    ‖x‖ ^ 2 ≤ 3 * r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, r ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := (sq_le_sq₀ (abs_nonneg (x i)) hr).2 (hx i)
      simpa only [sq_abs] using h
    _ = _ := by simp

theorem cutoff_support : tsupport χ₀ ⊆ Metric.ball (0:Space) (1/2) := by
  have h : tsupport χ₀ ⊆ Metric.closedBall (0:Space) (3/8) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun hn => hx (cutoff_zero hn.le)
  exact h.trans (Metric.closedBall_subset_ball (by norm_num))

end ChaplyginBlowup.SpatialCutoff
