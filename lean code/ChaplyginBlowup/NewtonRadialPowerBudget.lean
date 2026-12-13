import ChaplyginBlowup.RadialPowerEnvelope

/-! The radial contribution of the Newton perturbation grows at most
linearly in the fixed spatial radius when the radius covers the slab. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem radialPowerEnvelope_inverseBudget_le {a T R : ℝ}
    (ha : 1 < a) (hT : 0 ≤ T) (hR : 0 < R) (hTR : T ≤ R) :
    let μ := volume.restrict (Ioi (0:ℝ))
    let B := radialPowerEnvelope a R
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ ≤
      ENNReal.ofReal (R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ))) := by
  intro μ B
  let C₁ := 1+(a-1)⁻¹
  let C₄ := 1+(4*a-1)⁻¹
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    have h := (sub_pos.mpr ha).le
    positivity
  have ha₄ : 1 < 4*a := by linarith only [ha]
  have hC₄ : 0 ≤ C₄ := by
    dsimp only [C₄]
    have h := (sub_pos.mpr ha₄).le
    positivity
  have h₁ : eLpNorm B 1 μ = ENNReal.ofReal (R*C₁) := by
    simpa only [μ,B,C₁,ENNReal.toReal_one,mul_one,div_one,Real.rpow_one] using
      eLpNorm_radialPowerEnvelope (p := 1) (a := a) hR (by simp) (by simpa only [ENNReal.toReal_one,mul_one] using ha)
  have h₄ : eLpNorm B 4 μ = ENNReal.ofReal ((R*C₄)^(1/4:ℝ)) := by
    simpa only [μ,B,C₄,ENNReal.toReal_ofNat,mul_comm a 4] using
      eLpNorm_radialPowerEnvelope (p := 4) (a := a) hR (by norm_num)
        (by simpa only [ENNReal.toReal_ofNat,mul_comm a 4] using ha₄)
  rw [h₁,h₄,ENNReal.ofReal_rpow_of_nonneg hT (by norm_num : (0:ℝ) ≤ 3/4),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT _),← ENNReal.ofReal_add (mul_nonneg hR.le hC₁)
      (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg (mul_nonneg hR.le hC₄) _))]
  apply ENNReal.ofReal_le_ofReal
  change R*C₁+T^(3/4:ℝ)*(R*C₄)^(1/4:ℝ) ≤ R*(C₁+C₄^(1/4:ℝ))
  rw [mul_add R C₁ (C₄^(1/4:ℝ))]
  apply add_le_add le_rfl
  calc
    _ ≤ R^(3/4:ℝ)*(R*C₄)^(1/4:ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT hTR (by norm_num)) (Real.rpow_nonneg (mul_nonneg hR.le hC₄) _)
    _ = (R^(3/4:ℝ)*R^(1/4:ℝ))*C₄^(1/4:ℝ) := by rw [Real.mul_rpow hR.le hC₄,mul_assoc]
    _ = _ := by rw [← Real.rpow_add hR,show (3/4:ℝ)+1/4 = 1 by norm_num,Real.rpow_one]

end ChaplyginBlowup.Acoustic
