import ChaplyginBlowup.ProfileAngularPrimitive
import ChaplyginBlowup.AngleEstimate
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Gevrey estimates for the actual period-normalized primitive used
in the initial longitudinal profile. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Angle

theorem averageOf_profile_eq_zero {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    averageOf period (profile ν) = 0 := by
  have he := (profile_periodic hν hν₁).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add,show -Real.pi+period = Real.pi by dsimp [period]; ring] at he
  rw [averageOf,he,profile_mean_zero,smul_zero]

theorem exists_normalizedPrimitive_profile_Gevrey :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      let F := normalizedPrimitive period (profile ν)
      ContDiff ℝ ∞ F ∧ Function.Periodic F period ∧
      ∀ n θ, |iteratedDeriv n F θ| ≤ C^(n+1)*(n.factorial:ℝ)^2*(ν⁻¹)^n := by
  obtain ⟨B,hB,hProfile⟩ := exists_profile_constant
  let C := max B (2*period*B)
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ν hν hν₁ F
  have hF := profile_smooth hν hν₁
  have hP := profile_periodic hν hν₁
  have h₀ := averageOf_profile_eq_zero hν hν₁
  have hD (θ : ℝ) : HasDerivAt F (profile ν θ) θ :=
    normalizedPrimitive_hasDerivAt period hF.continuous θ
  have hderiv : deriv F = profile ν := funext fun θ => (hD θ).deriv
  have hSmooth : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun θ => (hD θ).differentiableAt,hderiv ▸ hF⟩
  refine ⟨hSmooth,normalizedPrimitive_periodic period_pos hF.continuous hP h₀,?_⟩
  intro n θ
  cases n with
  | zero =>
      have hAtZero (s : ℝ) : ‖profile ν s‖ ≤ B := by
        simpa [Real.norm_eq_abs] using hProfile ν hν hν₁ 0 s
      have hBound := (normalizedPrimitive_norm_le period_pos hF.continuous hP h₀ hAtZero θ).trans
        (le_max_right B (2*period*B))
      simpa only [iteratedDeriv_zero,Nat.zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,one_pow,
        pow_zero,mul_one,Real.norm_eq_abs] using hBound
  | succ n =>
      rw [iteratedDeriv_succ',hderiv]
      refine (hProfile ν hν hν₁ n θ).trans ?_
      have hCpow : B^(n+1) ≤ C^(n+1+1) :=
        (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ hC (by omega))
      have hFact : (n.factorial:ℝ)^2 ≤ ((n+1).factorial:ℝ)^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))) _
      exact mul_le_mul
        (mul_le_mul hCpow hFact (sq_nonneg _) (pow_nonneg (zero_le_one.trans hC) _))
        (pow_le_pow_right₀ ((one_le_inv₀ hν).mpr hν₁) (Nat.le_succ n))
        (pow_nonneg (inv_nonneg.mpr hν.le) _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (sq_nonneg _))

end ChaplyginBlowup.Angle
