import ChaplyginBlowup.NewtonLinearScaledOrderCost

/-! The high background norm from the original spatial inverse and the
low source norm enter the same scaled estimate with one frequency cost. -/

noncomputable section

namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 2700000 in
theorem scaledInverseNorm_le_of_physicalCaps {freq K D X Y Z Q : ℝ}
    (hf : 1 ≤ freq) (hK : 0 ≤ K) (hD : 0 ≤ D) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (b j : ℕ) (hQ : Q ≤ K*(2*freq^j*X+D*(1+freq^(j+2)*Z)*(freq^b*Y))) :
    Q ≤ (K*max 2 D*freq^(j+b+2))*(X+(1+Z)*Y) := by
  let P := freq^(j+b+2)
  have hP : 0 ≤ P := pow_nonneg (zero_le_one.trans hf) _
  have hHigh : freq^j ≤ P := pow_le_pow_right₀ hf (by omega)
  have hLow : freq^b ≤ P := pow_le_pow_right₀ hf (by omega)
  have hProd : freq^(j+2)*freq^b = P := by
    dsimp only [P]
    rw [← pow_add,show j+2+b = j+b+2 by omega]
  have hXPhase : 2*freq^j*X ≤ max 2 D*(P*X) := by
    have hPX : 0 ≤ P*X := mul_nonneg hP hX
    calc
      _ = 2*(freq^j*X) := by ring
      _ ≤ 2*(P*X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHigh hX) zero_le_two
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hPX
  have hPhase : (1+freq^(j+2)*Z)*(freq^b*Y) ≤ P*((1+Z)*Y) := calc
    _ = freq^b*Y+(freq^(j+2)*freq^b)*(Z*Y) := by ring
    _ ≤ P*Y+P*(Z*Y) := by rw [hProd]; exact add_le_add (mul_le_mul_of_nonneg_right hLow hY) le_rfl
    _ = _ := by ring
  have hYPhase : D*(1+freq^(j+2)*Z)*(freq^b*Y) ≤ max 2 D*(P*((1+Z)*Y)) := by
    calc
      _ = D*((1+freq^(j+2)*Z)*(freq^b*Y)) := by ring
      _ ≤ D*(P*((1+Z)*Y)) := mul_le_mul_of_nonneg_left hPhase hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg hP (mul_nonneg (add_nonneg zero_le_one hZ) hY))
  calc
    Q ≤ K*(2*freq^j*X+D*(1+freq^(j+2)*Z)*(freq^b*Y)) := hQ
    _ ≤ K*(max 2 D*(P*X)+max 2 D*(P*((1+Z)*Y))) :=
      mul_le_mul_of_nonneg_left (add_le_add hXPhase hYPhase) hK
    _ = _ := by dsimp only [P]; ring

end ChaplyginBlowup.Newton
