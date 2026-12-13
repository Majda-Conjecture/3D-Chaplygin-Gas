import Mathlib.Tactic
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! The quantitative frame update preserves the tilt interval and has
summable coupling errors at the prescribed outer iteration scales. -/

noncomputable section

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 7500000 in
theorem frame_renewal_step {x_old x_target σ e a a' β' : ℝ}
    (hx : 12000 ≤ x_old) (hy : x_old ≤ x_target) (hσ : 0 ≤ σ) (hPrior : σ^2*x_old^2 ≤ 2)
    (he : e ≤ (x_old^10)⁻¹)
    (hCoupling : |a'/a-1| ≤ (x_target^4)⁻¹+σ^2*(x_target^2)⁻¹+8*σ*(x_target^3)⁻¹+e)
    (hTilt : |x_target^2*β'-1| ≤ 1500*σ+e) :
    |a'/a-1| ≤ 22*(x_old^4)⁻¹ ∧
      1/2 ≤ β'*x_target^2 ∧ β'*x_target^2 ≤ 2 := by
  have hx₁ : 1 ≤ x_old := by linarith only [hx]
  have hx₀ : 0 < x_old := by linarith only [hx]
  have hy₀ : 0 < x_target := hx₀.trans_le hy
  have hσx : σ*x_old ≤ 2 := by
    apply (sq_le_sq₀ (mul_nonneg hσ hx₀.le) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [mul_pow]
    linarith only [hPrior]
  have hσRatio : σ ≤ 2/x_old := (le_div_iff₀ hx₀).mpr hσx
  have hσ₁ : σ ≤ 1/6000 := hσRatio.trans (by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) < 12000) hx
    norm_num at h ⊢
    exact h)
  have hI (n : ℕ) : (x_target^n)⁻¹ ≤ (x_old^n)⁻¹ :=
    inv_anti₀ (pow_pos hx₀ _) (pow_le_pow_left₀ hx₀.le hy n)
  have hE := he.trans (inv_anti₀ (pow_pos hx₀ _) (pow_le_pow_right₀ hx₁ (by decide : 4 ≤ 10)))
  have hC₁ : σ^2*(x_target^2)⁻¹ ≤ 4*(x_old^4)⁻¹ := calc
    _ ≤ (2/x_old)^2*(x_old^2)⁻¹ := mul_le_mul (pow_le_pow_left₀ hσ hσRatio 2) (hI 2)
      (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp [hx₀.ne']; ring
  have hC₂ : 8*σ*(x_target^3)⁻¹ ≤ 16*(x_old^4)⁻¹ := calc
    _ ≤ (8*(2/x_old))*(x_old^3)⁻¹ := mul_le_mul
      (mul_le_mul_of_nonneg_left hσRatio (by norm_num)) (hI 3)
      (inv_nonneg.mpr (pow_nonneg hy₀.le _)) (by positivity)
    _ = _ := by field_simp [hx₀.ne']; ring
  refine ⟨hCoupling.trans (by linarith only [hI 4,hC₁,hC₂,hE]),?_⟩
  have hE₂ : e ≤ 1/4 := by
    have hP : (2:ℝ)^10 ≤ x_old^10 := pow_le_pow_left₀ (by norm_num) (by linarith only [hx]) 10
    exact he.trans ((inv_anti₀ (by norm_num) hP).trans (by norm_num))
  have hTil : |x_target^2*β'-1| ≤ 1/2 := hTilt.trans (by linarith only [hE₂,hσ₁])
  obtain ⟨hle,hge⟩ := abs_le.mp hTil
  rw [mul_comm β' (x_target^2)]
  constructor <;> linarith only [hle,hge]

end ChaplyginBlowup.Ray
