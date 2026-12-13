import ChaplyginBlowup.OpenAIGeometry.PhysicalBounds

/-! The Gram propagator cost is polynomial in the same seed scale.
Use the actual geometric horizon and the lower bound for the first window. -/

noncomputable section

namespace ChaplyginBlowup.Ray

open EulerPacketMovingFrame

set_option maxHeartbeats 6500000 in
theorem PhysicalGeometryData.gram_factor_le_of_first_seed_scale
    {E : Type*} (D : PhysicalGeometryData E)
    {S K X : ℝ} (hX : 0 < X) (hΘ : D.Θ ≤ 4*X^2)
    (hS : (X^(498:ℕ))⁻¹ ≤ S) (start : D.t₀ = 0) (horizon : D.time D.H = S) :
    K^2*(560*D.Θ^10/D.ε) ≤ (4480*(4:ℝ)^10)*K^2*X^(520:ℕ) := by
  have hXpow : 0 < X^498 := pow_pos hX _
  have clock : D.a*S = D.ε*D.H := by
    rw [← horizon]
    change D.a*(D.t₀+(D.ε/D.a)*D.H) = D.ε*D.H
    rw [start,zero_add]
    field_simp [D.a_pos.ne']
  have den : (1/2:ℝ)*(X^498)⁻¹ ≤ D.a*S :=
    mul_le_mul D.a_lower hS (inv_nonneg.mpr hXpow.le) D.a_pos.le
  have denPos : 0 < (1/2:ℝ)*(X^498)⁻¹ := by positivity
  have hε : D.ε⁻¹ ≤ 8*X^500 := calc
    _ = D.H/(D.a*S) := by
      rw [clock]
      field_simp [D.epsilon_pos.ne',D.horizon_pos.ne']
    _ ≤ (4*X^2)/((1/2:ℝ)*(X^498)⁻¹) :=
      (div_le_div_of_nonneg_right (D.horizon_le_Theta.trans hΘ) (denPos.trans_le den).le).trans
        (div_le_div_of_nonneg_left (by positivity) denPos den)
    _ = _ := by
      rw [show (1/2:ℝ)*(X^498)⁻¹ = (2*X^498)⁻¹ by field_simp [hXpow.ne'] <;> ring,
        div_inv_eq_mul]
      calc
        4*X^2*(2*X^498) = 8*(X^2*X^498) := by ring
        _ = _ := by rw [← pow_add] <;> norm_num
  have HT : D.Θ^10 ≤ (4:ℝ)^10*X^20 := by
    have h := pow_le_pow_left₀ D.Theta_pos.le hΘ 10
    rw [mul_pow,← pow_mul] at h
    exact h
  change K^2*(560*D.Θ^10/D.ε) ≤ _
  calc
    _ = K^2*(560*D.Θ^10*D.ε⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ K^2*(560*((4:ℝ)^10*X^20)*(8*X^500)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left HT (by norm_num)) hε
          (inv_nonneg.mpr D.epsilon_pos.le) (by positivity)) (sq_nonneg _)
    _ = _ := by
      calc
        _ = (4480*(4:ℝ)^10)*K^2*(X^20*X^500) := by ring
        _ = _ := by rw [← pow_add] <;> norm_num

end ChaplyginBlowup.Ray
