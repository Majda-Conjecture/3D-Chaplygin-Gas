import ChaplyginBlowup.ManuscriptAngularProfile
import ChaplyginBlowup.ManuscriptPacketCutoffWeights
import ChaplyginBlowup.ProfileAngularPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Uniform bounds for the literal periodic wave of the pinned supplement. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
open ChaplyginBlowup.ManuscriptPacketCutoff

namespace ChaplyginBlowup.ManuscriptPacketAngle

open Angle (period period_pos)

theorem deriv_profile {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    deriv (profile ν) = slope ν := funext (fun x => (profile_hasDerivAt hν hν₁ x).deriv)

theorem profile_averageOf_zero {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    Angle.averageOf Angle.period (profile ν) = 0 := by
  have hShift := (profile_periodic hν hν₁).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add,show -Real.pi+period = Real.pi by dsimp [period]; ring] at hShift
  rw [Angle.averageOf,hShift,profile_mean_zero,smul_zero]

theorem bump_gevrey_of_uniform_bound {C ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (hC : ∀ n t, |iteratedDeriv n angularBump t| ≤ C^(n+1)*(n.factorial:ℝ)^2)
    (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (bump ν) t| ≤ C^(n+1)*(n.factorial:ℝ)^2*(ν⁻¹)^n := by
  obtain ⟨a,ha⟩ := bump_local hν hν₁ t
  have he : (fun y : ℝ => angularBump ((y-a)/ν)) =
      fun y => (fun z => angularBump (ν⁻¹*z)) (y-a) := by funext y; rw [div_eq_inv_mul]
  have hSmooth : ContDiff ℝ n angularBump := angularBump_properties.1.of_le (mod_cast le_top)
  rw [ha.iteratedDeriv_eq,he,iteratedDeriv_comp_sub_const (f := fun z : ℝ => angularBump (ν⁻¹*z)) (s := a) (n := n),
    iteratedDeriv_comp_const_mul hSmooth ν⁻¹]
  simp only [abs_mul,abs_pow,abs_inv,abs_of_pos hν]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hC n _) (by positivity)

/-- The normalized periodic primitive has a zeroth-order bound uniform in width. -/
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
  obtain ⟨Cb,hCb,hB⟩ := angularBump_gevrey.uniform
  have hB' (n : ℕ) (t : ℝ) : |iteratedDeriv n angularBump t| ≤ Cb^(n+1)*(n.factorial:ℝ)^2 := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hB n t
  let C := max Cb (max period 2)
  have hC₀ : Cb ≤ C := le_max_left ..
  have hC : 1 ≤ C := hCb.trans hC₀
  have hcp : period ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hTwo : (2:ℝ) ≤ C := (le_max_right ..).trans (le_max_right ..)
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
        _ ≤ (2*ν⁻¹) * (Cb^(n+1) * (n.factorial:ℝ)^2 * (ν⁻¹)^n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hν.le))
            (bump_gevrey_of_uniform_bound hν hν₁ hB' n t) (abs_nonneg _) (by positivity)
        _ = 2 * Cb^(n+1) * (n.factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by rw [pow_succ]; ring
        _ ≤ C * C^(n+1) * ((n+1).factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by gcongr
        _ = C^((n+1)+1) * ((n+1).factorial:ℝ)^2 * (ν⁻¹)^(n+1) := by rw [pow_succ' C (n+1)]

end ChaplyginBlowup.ManuscriptPacketAngle
