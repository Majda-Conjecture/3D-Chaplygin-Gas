import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The complete-flow estimate uses the duration, distortion, and the
ratio between the transported distance and the physical weight radius. -/

namespace ChaplyginBlowup.Acoustic

theorem manuscriptExactFlow_scalarBounds_le_exp
    {T D R K P dLow Bphys G : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hR : T ≤ R)
    (hP : 0 < P) (hL : 0 ≤ dLow) (hB : 0 ≤ Bphys) (hG : 1 ≤ G)
    (hLog : Real.log P ≤ Bphys * G) (hTime : 1 + T ≤ P ^ dLow)
    (hSound : 1 + D ≤ P ^ dLow) (hFlow : K ≤ P ^ dLow) :
    let B := 1 + dLow * Bphys
    1 ≤ B ∧ 1 + T ≤ Real.exp (B * G) ∧ K ≤ Real.exp (B * G) ∧
      1 + D * T / R ≤ Real.exp (B * G) := by
  intro B
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hL hB)
  have hCap : P ^ dLow ≤ Real.exp (B * G) := by
    rw [Real.rpow_def_of_pos hP]
    apply Real.exp_le_exp.mpr
    calc
      Real.log P * dLow ≤ (Bphys * G) * dLow := mul_le_mul_of_nonneg_right hLog hL
      _ ≤ B * G := by
        dsimp only [B]
        rw [add_mul, one_mul, mul_comm (Bphys * G) dLow, ← mul_assoc dLow Bphys G]
        exact le_add_of_nonneg_left (zero_le_one.trans hG)
  have hDist : 1 + D * T / R ≤ 1 + D := by
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_of_le_one_right hD ((div_le_one (hT.trans_le hR)).mpr hR))
  exact ⟨hB₁, hTime.trans hCap, hFlow.trans hCap, hDist.trans (hSound.trans hCap)⟩

end ChaplyginBlowup.Acoustic
