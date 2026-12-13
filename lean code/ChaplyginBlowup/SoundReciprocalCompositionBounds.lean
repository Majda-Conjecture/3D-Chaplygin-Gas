import ChaplyginBlowup.NonlinearCoefficientComposition
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The reciprocal-sound map gives the factorial coefficient bound
used for the actual mass residual. Its perturbation vanishes at rest. -/

noncomputable section

open Set
open scoped Nat ContDiff
namespace ChaplyginBlowup.Acoustic

theorem reciprocalSoundPerturbation_eq_mul (x : ℝ) (hx : 1+x ≠ 0) :
    (1+x)⁻¹-1 = -((1+x)⁻¹*x) := by
  field_simp
  ring

set_option maxHeartbeats 6500000 in
theorem norm_iteratedFDeriv_reciprocalSoundPerturbation
    {x : ℝ} (hx : 0 < 1+x) {k : ℕ} (hk : 0 < k) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => (1+y)⁻¹-1) x‖ =
      (k.factorial:ℝ)*((1+x)⁻¹)^(k+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hF : (fun y : ℝ => (1+y)⁻¹-1) = fun y => (-1)+(1*y+1)⁻¹ := by
    funext y
    simp only [one_mul]
    rw [add_comm 1 y]
    ring
  rw [hF,iteratedDeriv_const_add hk,iteratedDeriv_eq_iterate,iter_deriv_inv_linear]
  have hExp : (-1-(k:ℤ)) = -(((k+1):ℕ):ℤ) := by omega
  dsimp only
  rw [one_mul,add_comm x 1,one_pow,mul_one,hExp,zpow_neg,zpow_natCast,← inv_pow,norm_mul,norm_mul]
  simp only [norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]

set_option maxHeartbeats 4000000 in
theorem norm_iteratedFDeriv_reciprocalSoundPerturbation_le
    {x P : ℝ} (hx : 0 < 1+x) (hP : 1 ≤ P) (hInv : (1+x)⁻¹ ≤ P)
    {m k : ℕ} (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => (1+y)⁻¹-1) x‖ ≤
      ((m.factorial:ℝ)+1)*P^(m+1) := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hInv₀ : 0 ≤ (1+x)⁻¹ := inv_nonneg.mpr hx.le
  have hPow : P ≤ P^(m+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hP (show 1 ≤ m+1 by omega)
  cases k with
  | zero =>
    have hf : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc
      _ = ‖(1+x)⁻¹-1‖ := by simp
      _ ≤ P+1 := (norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg hInv₀,norm_one]; exact add_le_add hInv le_rfl)
      _ ≤ 2*P := by linarith
      _ ≤ _ := mul_le_mul (by linarith only [hf]) hPow hP₀ (by positivity)
  | succ k =>
    rw [norm_iteratedFDeriv_reciprocalSoundPerturbation hx (Nat.succ_pos k)]
    have hF : (((k+1).factorial:ℕ):ℝ) ≤ m.factorial := by
      exact_mod_cast Nat.factorial_le hk
    have hPow' : ((1+x)⁻¹)^(k+1+1) ≤ P^(m+1) :=
      (pow_le_pow_left₀ hInv₀ hInv _).trans (pow_le_pow_right₀ hP (by omega))
    exact mul_le_mul (hF.trans (le_add_of_nonneg_right zero_le_one)) hPow'
      (pow_nonneg hInv₀ _) (by positivity)

end ChaplyginBlowup.Acoustic
