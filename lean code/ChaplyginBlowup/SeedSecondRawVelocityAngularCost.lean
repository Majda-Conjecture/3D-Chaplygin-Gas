import ChaplyginBlowup.SeedPolynomialPhysicalMixedNorm

/-! The angular factorial paid by the second velocity remainder occurs
once, even after the spatial radius and the time orders are enlarged. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem second_raw_velocity_angular_cost {price Z r L A E D : ℝ} (hz : 0 ≤ Z) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hE : 0 ≤ E) (hD : 0 ≤ D) {i b : ℕ} (hi : i ≤ b) (j : ℕ) :
    let w := (16*Z)^j*(j.factorial:ℝ)^2
    let a := Z*(4*Z)^j*(j.factorial:ℝ)^2
    price*w+(a+(2:ℝ)^i*L*A*(4*r*a))+(2:ℝ)^i*E*D*A*a ≤
      (price+(Z+(2:ℝ)^b*L*A*(4*r*Z))+(2:ℝ)^b*E*D*A*Z)*w := by
  intro w a
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  have a₀ : 0 ≤ a := by dsimp only [a]; positivity
  have w₀ : 0 ≤ w := by dsimp only [w]; positivity
  have d : 0 ≤ 4*Z := by positivity
  have h : a ≤ Z*w := by
    dsimp only [a,w]
    rw [← mul_assoc]
    gcongr
    linarith only [hz]
  calc
    _ ≤ price*w+(Z*w+(2:ℝ)^b*L*A*(4*r*(Z*w)))+(2:ℝ)^b*E*D*A*(Z*w) := by gcongr
    _ = _ := by ring

end ChaplyginBlowup.Seed
