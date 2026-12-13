import ChaplyginBlowup.NewtonCarlemanControl
import ChaplyginBlowup.NewtonRadiusLossConstant

/-! Choose the loss for the first Newton half-step from the tame and
approximate-profile bounds before choosing the physical time or fields. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

theorem exists_carlemanNorm_translated_tame_inverse_radiusLoss
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq a δ : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → 1 ≤ a → 0 < δ → a+δ ≤ 2 →
      ∀ (Z F W : ℕ → ℝ≥0∞),
      carlemanNorm (a*G) freq Z ≤ ENNReal.ofReal (Real.exp (B*G))+1 →
      (∀ m, W m ≤ ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6))*
        (F m+(1+Z (m+2))*F 0)) →
      carlemanNorm ((a+δ)*G) freq W ≤
        ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*carlemanNorm (a*G) freq F := by
  obtain ⟨K,hK,hLoss⟩ := exists_carlemanNorm_tame_radiusLoss hC
  refine ⟨K+B+2,by positivity,?_⟩
  intro G freq a δ hG hf hLog ha hδ hRadius Z F W hTotal hBound
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hδ₁ : δ ≤ 1 := by linarith
  have hd : 1 ≤ δ⁻¹^15 := one_le_pow₀ ((one_le_inv₀ hδ).mpr hδ₁)
  have he : 1 ≤ ENNReal.ofReal (Real.exp (B*G)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hB hG₀))
  have hFactor : 2+carlemanNorm (a*G) freq Z ≤ 4*ENNReal.ofReal (Real.exp (B*G)) := by
    calc
      _ ≤ 2+(ENNReal.ofReal (Real.exp (B*G))+1) := add_le_add_right hTotal 2
      _ ≤ 2*ENNReal.ofReal (Real.exp (B*G))+
          (ENNReal.ofReal (Real.exp (B*G))+ENNReal.ofReal (Real.exp (B*G))) := by
        apply add_le_add
        · calc
            (2:ℝ≥0∞) = 2*1 := (mul_one _).symm
            _ ≤ _ := by gcongr
        · exact add_le_add le_rfl he
      _ = _ := by
        rw [← two_mul,← add_mul]
        norm_num
  have hBG : B*G ≤ B*G*δ⁻¹^15 := le_mul_of_one_le_right (mul_nonneg hB hG₀) hd
  have hExp : ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15)) *
      (4*ENNReal.ofReal (Real.exp (B*G))) ≤
      ENNReal.ofReal (Real.exp ((K+B+2)*G*δ⁻¹^15)) := by
    calc
      _ = 2*(2*(ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15)) *
          ENNReal.ofReal (Real.exp (B*G)))) := by
        conv_rhs => rw [← mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]
        ac_rfl
      _ ≤ 2*(2*(ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15)) *
          ENNReal.ofReal (Real.exp (B*G*δ⁻¹^15)))) := by gcongr
      _ = 2*(2*ENNReal.ofReal (Real.exp ((K+B)*G*δ⁻¹^15))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        congr 4
        ring
      _ ≤ 2*ENNReal.ofReal (Real.exp ((K+B+1)*G*δ⁻¹^15)) := by
        gcongr 2*?_
        exact two_mul_exp_radiusLoss_le hG hδ hδ₁
      _ ≤ _ := by
        simpa only [add_assoc,show (1:ℝ)+1 = 2 by norm_num] using
          (two_mul_exp_radiusLoss_le (K := K+B+1) hG hδ hδ₁)
  refine (hLoss hG hf hLog ha hδ hRadius Z F W hBound).trans ?_
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*(4*ENNReal.ofReal (Real.exp (B*G))))*
        carlemanNorm (a*G) freq F := by gcongr
    _ ≤ _ := by gcongr

end ChaplyginBlowup.Newton
