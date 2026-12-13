import ChaplyginBlowup.PeriodicBump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Construct the periodic primitive of mean zero from η_ν and its integral. -/
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ChaplyginBlowup.GevreyCutoff

namespace ChaplyginBlowup.Angle

def mass : ℝ := ∫ x in (-1:ℝ)..1, eta x
def average (ν : ℝ) : ℝ := ν * mass / period
def slope (ν t : ℝ) : ℝ := (ν * (1 - average ν))⁻¹ * (bump ν t - average ν)
def profile (ν t : ℝ) : ℝ := ∫ x in 0..t, slope ν x

theorem mass_bounds : 0 ≤ mass ∧ mass ≤ 2 := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x => (eta_range x).1), ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (-1:ℝ)) (b := 1) (by norm_num)
    (eta_smooth.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
    (fun x _ => (eta_range x).2)
  norm_num [mass] at hi ⊢
  exact hi

theorem average_bounds {ν : ℝ} (hν : 0 < ν) :
    0 ≤ average ν ∧ average ν ≤ ν / 2 := by
  have hm := mass_bounds
  have hπ := Real.pi_gt_three
  refine ⟨div_nonneg (mul_nonneg hν.le hm.1) period_pos.le, (div_le_iff₀ period_pos).mpr ?_⟩
  unfold period
  nlinarith [mul_nonneg hν.le (sub_nonneg.mpr hm.2), mul_pos hν (show 0 < Real.pi - 2 by linarith)]

private theorem integral_eta {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    (∫ x in a..b, eta x) = ∫ x : ℝ, eta x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  obtain ⟨hl, hr⟩ := eta_support (subset_tsupport _ hn)
  exact hx ⟨by linarith, by linarith⟩

theorem bump_integral {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    (∫ x in -Real.pi..Real.pi, bump ν x) = ν * mass := by
  have he : (∫ x in -Real.pi..Real.pi, bump ν x) =
      ∫ x in -Real.pi..Real.pi, eta (x/ν) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact bump_centered hν hν₁ ((abs_le.mpr hx).trans_lt (lt_add_one _))
  rw [he, intervalIntegral.integral_comp_div _ hν.ne', smul_eq_mul, mass,
    integral_eta (a := -Real.pi/ν) (b := Real.pi/ν)
      ((div_le_iff₀ hν).mpr (by linarith [Real.pi_gt_three]))
      ((le_div_iff₀ hν).mpr (by linarith [Real.pi_gt_three])),
    integral_eta (a := -1) (b := 1) le_rfl le_rfl]

theorem slope_continuous {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : Continuous (slope ν) :=
  continuous_const.mul ((bump_smooth hν hν₁).continuous.sub continuous_const)

theorem slope_periodic (ν : ℝ) : Function.Periodic (slope ν) period := by
  intro t
  simp only [slope, bump_periodic ν t]

theorem slope_even (ν t : ℝ) : slope ν (-t) = slope ν t := by
  simp only [slope, bump_even]

theorem slope_integral_period {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    (∫ x in 0..period, slope ν x) = 0 := by
  have hshift := (slope_periodic ν).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + period = Real.pi by dsimp [period]; ring] at hshift
  rw [hshift]
  unfold slope
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((bump_smooth hν hν₁).continuous.intervalIntegrable _ _)
      intervalIntegrable_const, bump_integral hν hν₁, intervalIntegral.integral_const, smul_eq_mul]
  have hP := period_pos.ne'
  rw [show Real.pi - -Real.pi = period by dsimp [period]; ring, average]
  rw [show period * (ν * mass / period) = ν * mass by field_simp, sub_self, mul_zero]

theorem profile_hasDerivAt {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (t : ℝ) :
    HasDerivAt (profile ν) (slope ν t) t :=
  ((slope_continuous hν hν₁).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem profile_periodic {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : Function.Periodic (profile ν) period := by
  intro t
  rw [profile, (slope_periodic ν).intervalIntegral_add_eq_add 0 t
    (fun a b => (slope_continuous hν hν₁).intervalIntegrable a b), zero_add,
    slope_integral_period hν hν₁, add_zero, profile]

theorem profile_odd (ν t : ℝ) : profile ν (-t) = -profile ν t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (slope ν)
  simp only [slope_even, neg_zero] at h
  rw [profile, intervalIntegral.integral_symm, ← h, profile]

theorem profile_mean_zero (ν : ℝ) : (∫ t in -Real.pi..Real.pi, profile ν t) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (profile ν)
  simp only [profile_odd, neg_neg, intervalIntegral.integral_neg] at h
  linarith

private theorem one_sub_average {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : 1/2 ≤ 1 - average ν := by
  linarith [(average_bounds hν).2]

theorem profile_at_zero (ν : ℝ) : profile ν 0 = 0 := by simp [profile]

theorem profile_slope_zero {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    deriv (profile ν) 0 = ν⁻¹ := by
  have ha : 0 < 1-average ν := by linarith [one_sub_average hν hν₁]
  rw [(profile_hasDerivAt hν hν₁ 0).deriv, slope,
    bump_centered hν hν₁ (t := 0) (by simp; linarith [Real.pi_pos]), zero_div, eta_at_zero]
  field_simp

theorem slope_bounds {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (t : ℝ) :
    -1 ≤ slope ν t ∧ slope ν t ≤ ν⁻¹ := by
  have ha := one_sub_average hν hν₁
  have hpos : 0 < 1-average ν := by linarith
  have hm := average_bounds hν
  obtain ⟨hb, hb'⟩ := bump_range hν hν₁ t
  rw [slope, ← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ (mul_pos hν hpos)).mpr
    nlinarith [mul_nonneg hν.le (sub_nonneg.mpr ha)]
  · apply (div_le_iff₀ (mul_pos hν hpos)).mpr
    rwa [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul, sub_le_sub_iff_right]

end ChaplyginBlowup.Angle
