import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic

/-! The factor two in the true ordered product is absorbed at the same
radius loss in the Newton recurrence. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

theorem two_mul_exp_radiusLoss_le {K G δ : ℝ} (hG : 1 ≤ G)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (2:ℝ≥0∞)*ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15)) ≤
      ENNReal.ofReal (Real.exp ((K+1)*G*δ⁻¹^15)) := by
  have hInv : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ₁
  have hd : 1 ≤ δ⁻¹^15 := one_le_pow₀ hInv
  have hF : 1 ≤ G*δ⁻¹^15 := one_le_mul_of_one_le_of_one_le hG hd
  have hTwo : (2:ℝ) ≤ Real.exp (G*δ⁻¹^15) := by
    have he := Real.add_one_le_exp (1:ℝ)
    norm_num at he
    exact he.trans (Real.exp_le_exp.mpr hF)
  have hExp : 2*Real.exp (K*G*δ⁻¹^15) ≤ Real.exp ((K+1)*G*δ⁻¹^15) := by
    calc
      _ ≤ Real.exp (G*δ⁻¹^15)*Real.exp (K*G*δ⁻¹^15) :=
        mul_le_mul_of_nonneg_right hTwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simpa only [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hExp

end ChaplyginBlowup.Newton
