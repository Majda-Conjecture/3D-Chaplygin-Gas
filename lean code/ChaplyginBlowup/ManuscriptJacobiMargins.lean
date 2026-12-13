import ChaplyginBlowup.CoupledInverseThreshold

/-! Keep the unweighted coercivity in the energy inverse and use the
weighted margin only in the subsequent Jacobi estimates. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- A common lower bound used in an earlier interface supplies both margins. -/
theorem jacobi_margins_of_weighted_bound {κ : ℝ} (hκ : 0 ≤ κ)
    (k ell βmax Cβ : ℝ) (hell : 0 ≤ ell) (hβ : 0 ≤ βmax) (hCβ : 0 ≤ Cβ)
    (h : κ ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2) :
    κ ≤ 1-k*ell^2 ∧ κ/2 ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2 := by
  refine ⟨h.trans ?_,(half_le_self hκ).trans h⟩
  exact (sub_le_self _ (mul_nonneg hCβ (sq_nonneg ell))).trans
    (sub_le_self _ (mul_nonneg hβ hell))

/-- The effective curvature inequality and the manuscript's weighted
drift inequality supply the two coercivity bounds on the same interval. -/
theorem jacobi_margins_of_manuscript_drift
    {T Cinv Rγ k κ κeff βmax Cβ : ℝ} (hT : 0 ≤ T) (hInv : 0 < Cinv)
    (hγ : Rγ ≤ 2*Real.log (Real.pi*Cinv))
    (hβ : 0 ≤ βmax) (hCβ : 0 ≤ Cβ) (hFixed : κ ≤ κeff)
    (hCurv : κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ)
    (hDrift : Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2) :
    let ell := (T/Real.pi)*Real.exp (Rγ/2)
    κ ≤ 1-k*ell^2 ∧ κ/2 ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2 := by
  intro ell
  obtain ⟨hell,hUp⟩ := jacobi_time_constant_le hT hInv hγ
  have hExp : Real.exp (Rγ/2)^2 = Real.exp Rγ := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he : k*ell^2 = k*T^2/Real.pi^2*Real.exp Rγ := by
    dsimp only [ell]
    rw [mul_pow,div_pow,hExp]
    ring
  have hBounds : βmax*ell+Cβ*ell^2 ≤ κeff/2 := by
    calc
      _ ≤ βmax*(Cinv*T)+Cβ*(Cinv*T)^2 := add_le_add
        (mul_le_mul_of_nonneg_left hUp hβ)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell hUp 2) hCβ)
      _ = Cinv*T*βmax+Cinv^2*T^2*Cβ := by ring
      _ ≤ _ := hDrift
  rw [he]
  exact ⟨hFixed.trans hCurv,by linarith only [hFixed,hCurv,hBounds]⟩

/-- Absorb the factor two in the weighted reciprocal into one power of
the low parameter. -/
theorem half_coercivity_inverse_le_pow_succ {P κ : ℝ} {a : ℕ}
    (hP : 2 ≤ P) (hCap : κ⁻¹ ≤ P^a) : (κ/2)⁻¹ ≤ P^(a+1) := by
  rw [inv_div,div_eq_mul_inv,pow_succ,mul_comm (P^a)]
  exact (mul_le_mul_of_nonneg_left hCap zero_le_two).trans
    (mul_le_mul_of_nonneg_right hP (pow_nonneg (zero_le_two.trans hP) _))

/-- The fixed background budget includes the one additional power for the
weighted reciprocal. -/
theorem half_coercivity_inverse_le_fixed_power {P κ : ℝ} {a : ℕ} (b : ℕ)
    (hP : 2 ≤ P) (hCap : κ⁻¹ ≤ P^a) : (κ/2)⁻¹ ≤ P^(2*(b+3)+1+a) :=
  (half_coercivity_inverse_le_pow_succ hP hCap).trans
    (pow_le_pow_right₀ (one_le_two.trans hP) (by omega))

end ChaplyginBlowup.Acoustic
