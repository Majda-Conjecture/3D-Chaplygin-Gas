import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Leading initial data at the seed scales, with the angular factor lifted from a periodic function at scale ν₀.
The velocity points in the fixed direction e₂, so only its second component is needed. -/
noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Seed

def component (μ X : ℝ) (χ : Space → ℝ) (f : ℝ → ℝ) (x : Space) (θ : ℝ) : ℝ :=
  (μ * (X ^ (10 : ℕ))⁻¹ * χ (X ^ (1000 : ℕ) • x)) * f θ

/-- Differentiate the product k times in the angular variable and then take its rth spatial Fréchet derivative. -/
theorem jet_eq (μ X : ℝ) (χ : Space → ℝ) (f : ℝ → ℝ)
    (r k : ℕ) (hχ : ContDiff ℝ r χ) (x : Space) (θ : ℝ) :
    iteratedFDeriv ℝ r (fun y => iteratedDeriv k (component μ X χ f y) θ) x =
      (μ * (X ^ (10 : ℕ))⁻¹ * iteratedDeriv k f θ * (X ^ (1000 : ℕ)) ^ r) •
        iteratedFDeriv ℝ r χ (X ^ (1000 : ℕ) • x) := by
  have hfun : (fun y : Space => iteratedDeriv k (component μ X χ f y) θ) =
      fun y => (μ * (X ^ (10 : ℕ))⁻¹ * iteratedDeriv k f θ) • χ (X ^ (1000 : ℕ) • y) := by
    funext y
    change iteratedDeriv k (fun a => (μ * (X ^ (10 : ℕ))⁻¹ * χ (X ^ (1000 : ℕ) • y)) * f a) θ = _
    rw [iteratedDeriv_const_mul_field, smul_eq_mul]
    ring
  have hd : ContDiff ℝ (r : ℕ∞ω) (fun y : Space => X ^ (1000 : ℕ) • y) :=
    contDiff_const_smul _
  have hscaled : ContDiffAt ℝ r (fun y : Space => χ (X ^ (1000 : ℕ) • y)) x :=
    (hχ.comp hd).contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply' hscaled,
    iteratedFDeriv_comp_const_smul _ hχ, smul_smul]

private theorem factorial_product (r k : ℕ) :
    (r.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 ≤ ((r+k).factorial : ℝ) ^ 2 := by
  have hn := Nat.le_of_dvd (Nat.factorial_pos (r+k)) (Nat.factorial_mul_factorial_dvd_factorial_add r k)
  have h : (r.factorial : ℝ) * (k.factorial : ℝ) ≤ ((r+k).factorial : ℝ) := by exact_mod_cast hn
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- The Gevrey bounds on the fixed cutoff and the angular profile give a constant C chosen before X.
The pointwise multilinear operator norm of each spatial derivative also bounds its coordinate derivatives. -/
theorem jet_bound (μ X C : ℝ) (hμ : 0 ≤ μ) (hX : 1 ≤ X) (hC : 1 ≤ C)
    (χ : Space → ℝ) (f : ℝ → ℝ) (r k : ℕ) (hχ : ContDiff ℝ r χ)
    (hχbound : ∀ y, ‖iteratedFDeriv ℝ r χ y‖ ≤ C ^ (r+1) * (r.factorial : ℝ)^2)
    (hfbound : ∀ θ, |iteratedDeriv k f θ| ≤
      C ^ (k+1) * (k.factorial : ℝ)^2 * (X ^ (1010 : ℕ)) ^ k)
    (x : Space) (θ : ℝ) :
    ‖iteratedFDeriv ℝ r (fun y => iteratedDeriv k (component μ X χ f y) θ) x‖ ≤
      μ * (C ^ 2) ^ (r+k+1) * X ^ (1010*(r+k)) * ((r+k).factorial : ℝ)^2 := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ha : (X ^ (10 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX)
  have hb : μ * (X ^ (10 : ℕ))⁻¹ ≤ μ := by simpa using mul_le_mul_of_nonneg_left ha hμ
  have hxpow : X ^ (1000*r+1010*k) ≤ X ^ (1010*(r+k)) :=
    pow_le_pow_right₀ hX (by omega)
  have hcpow : C ^ (r+k+2) ≤ (C ^ 2) ^ (r+k+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  rw [jet_eq μ X χ f r k hχ x θ, norm_smul, Real.norm_eq_abs]
  simp only [abs_mul, abs_pow, abs_inv, abs_of_nonneg hμ, abs_of_pos hXp]
  calc
    _ ≤ ((μ * (X ^ 10)⁻¹ * (C^(k+1) * (k.factorial : ℝ)^2 * (X^1010)^k)) * (X^1000)^r)
        * (C^(r+1) * (r.factorial : ℝ)^2) := by
          gcongr
          · exact hfbound θ
          · exact hχbound _
    _ = (μ * (X^10)⁻¹) * C^(r+k+2) * X^(1000*r+1010*k) *
        ((r.factorial : ℝ)^2 * (k.factorial : ℝ)^2) := by
          rw [show r+k+2 = (k+1)+(r+1) by omega, pow_add C, pow_add X,
            pow_mul X 1000 r, pow_mul X 1010 k]
          ring
    _ ≤ _ := by
      apply mul_le_mul _ (factorial_product r k) (by positivity)
          (by positivity)
      apply mul_le_mul _ hxpow (by positivity) (by positivity)
      exact mul_le_mul hb hcpow (by positivity) hμ

end ChaplyginBlowup.Seed
