import ChaplyginBlowup.AngleProfile
import ChaplyginBlowup.Seed
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Uniform bounds for f_ν and its derivatives at the scales used for the initial velocity. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
open ChaplyginBlowup.GevreyCutoff

namespace ChaplyginBlowup.Angle

theorem deriv_profile {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    deriv (profile ν) = slope ν := funext (fun x => (profile_hasDerivAt hν hν₁ x).deriv)

theorem profile_smooth {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : ContDiff ℝ ∞ (profile ν) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (profile_hasDerivAt hν hν₁ t).differentiableAt, ?_⟩
  rw [deriv_profile hν hν₁]
  exact contDiff_const.mul ((bump_smooth hν hν₁).sub contDiff_const)

/-- The endpoint identities f_ν(0) = f_ν(2π) = 0 and the bound f′_ν ≥ −1 give a bound independent of the width of the peak. -/
theorem profile_abs_le {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (t : ℝ) :
    |profile ν t| ≤ period := by
  let z := toIcoMod period_pos 0 t
  have hz : z ∈ Ico 0 period := toIcoMod_mem_Ico' period_pos t
  have hp := (profile_periodic hν hν₁).zsmul (toIcoDiv period_pos 0 t) z
  have hperiod : profile ν t = profile ν z := by
    simpa only [z, toIcoMod_add_toIcoDiv_zsmul] using hp
  have hlow (a b : ℝ) (hab : a ≤ b) :
      -(b-a) ≤ ∫ x in a..b, slope ν x := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab (intervalIntegrable_const (c := (-1:ℝ)))
      ((slope_continuous hν hν₁).intervalIntegrable _ _) (fun x _ => (slope_bounds hν hν₁ x).1)
    simpa using hi
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((slope_continuous hν hν₁).intervalIntegrable 0 z)
    ((slope_continuous hν hν₁).intervalIntegrable z period)
  rw [slope_integral_period hν hν₁] at hadd
  rw [hperiod, profile, abs_le]
  constructor <;> linarith [hlow 0 z hz.1, hlow z period hz.2.le, hz.1, hz.2]

/-- A single constant works for all admissible ν, all derivative orders, and all angles. -/
theorem exists_profile_constant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ (n : ℕ) (t : ℝ),
      |iteratedDeriv n (profile ν) t| ≤ C^(n+1) * (n.factorial : ℝ)^2 * (ν⁻¹)^n := by
  let C := max 130 (max period (2 * Real.exp 1))
  have hC₀ : (130:ℝ) ≤ C := le_max_left ..
  have hC : 1 ≤ C := by linarith
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hcp : period ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hcη : 2 * Real.exp 1 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, hC, ?_⟩
  intro ν hν hν₁ n t
  cases n with
  | zero => simpa using (profile_abs_le hν hν₁ t).trans hcp
  | succ n =>
    rw [iteratedDeriv_succ', deriv_profile hν hν₁]
    cases n with
    | zero =>
      have hνi : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).mpr hν₁
      have ha : |slope ν t| ≤ ν⁻¹ :=
        abs_le.mpr ⟨(neg_le_neg hνi).trans (slope_bounds hν hν₁ t).1, (slope_bounds hν hν₁ t).2⟩
      have hc2 : 1 ≤ C^2 := one_le_pow₀ hC
      simpa using ha.trans (le_mul_of_one_le_left (inv_nonneg.mpr hν.le) hc2)
    | succ k =>
      let n := k+1
      have hd : iteratedDeriv n (slope ν) t =
          (ν * (1 - average ν))⁻¹ * iteratedDeriv n (bump ν) t := by
        have hb : ContDiffAt ℝ n (bump ν) t := (bump_smooth hν hν₁).contDiffAt.of_le (mod_cast le_top)
        change iteratedDeriv n (fun y => (ν * (1 - average ν))⁻¹ * (bump ν y - average ν)) t = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hb contDiffAt_const]
        simp [n, iteratedDeriv_const]
      have hden : 1/2 ≤ 1 - average ν := by linarith [(average_bounds hν).2]
      have hdenp : 0 < 1-average ν := by linarith
      have hinv : (1-average ν)⁻¹ ≤ 2 :=
        (inv_le_comm₀ hdenp (by norm_num : (0:ℝ) < 2)).mpr (by simpa using hden)
      have hfac : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      change |iteratedDeriv n (slope ν) t| ≤ _
      rw [hd, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hν hdenp)), mul_inv_rev]
      calc
        _ ≤ (2*ν⁻¹) * (Real.exp 1 * 130^n * (n.factorial:ℝ)^2 * (ν⁻¹)^n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hν.le))
            (bump_gevrey hν hν₁ n t) (abs_nonneg _) (by positivity)
        _ = (2 * Real.exp 1) * 130^n * (n.factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by rw [pow_succ]; ring
        _ ≤ C * C^n * ((n+1).factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by gcongr
        _ ≤ C^((n+1)+1) * ((n+1).factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← pow_succ']
          exact pow_le_pow_right₀ hC (Nat.le_succ (n+1))

end ChaplyginBlowup.Angle
