import ChaplyginBlowup.SoundProfileTransverseArrayExponentialCost

/-! A common polynomial loss for the exact transverse prefactor and radius.
The separate bound for the derivative exponent is retained. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

def transverseProfileLogCostConstant (Cg Cm Cs Cv Cforce : ℝ) : ℝ :=
  40 * (272+10*Cm*(2:ℝ)^31) *
    (4*(60+Cforce*(2:ℝ)^31)*(320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)+220+15*Cg*(2:ℝ)^32)

theorem one_le_transverseProfileLogCostConstant {Cg Cm Cs Cv Cforce : ℝ}
    (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hCf : 0 ≤ Cforce) :
    1 ≤ transverseProfileLogCostConstant Cg Cm Cs Cv Cforce := by
  unfold transverseProfileLogCostConstant
  have hH : 1 ≤ 272+10*Cm*(2:ℝ)^31 := (by norm_num : (1:ℝ) ≤ 272).trans
    (le_add_of_nonneg_right (by positivity))
  have hL : 1 ≤ 4*(60+Cforce*(2:ℝ)^31)*(320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)+220+15*Cg*(2:ℝ)^32 := by
    have h₀ : 0 ≤ 4*(60+Cforce*(2:ℝ)^31)*(320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32) := by positivity
    have h₁ : 0 ≤ 15*Cg*(2:ℝ)^32 := by positivity
    linarith only [h₀,h₁]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hH) hL

theorem transverseProfileArrayLogCosts_le_common {Cg Cm Cs Cv Cforce U Q : ℝ}
    (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hCf : 0 ≤ Cforce)
    (hU : 0 ≤ U) (hQ : 1 ≤ Q) :
    let U₀ := 4*U
    let Uforce := (320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)*Q^32*U₀
    let U₁ := (60+Cforce*(2:ℝ)^31)*Q^16*Uforce
    let Uframe := (180+15*Cg*(2:ℝ)^32)*Q^31*U
    let V := 40*Q*(U₁+Uframe+40*U)
    let U' := transverseProfileLogCostConstant Cg Cm Cs Cv Cforce*Q^82*U
    (272+10*Cm*(2:ℝ)^31)*Q^33*V ≤ U' ∧ 24*Q*V ≤ U' := by
  intro U₀ Uforce U₁ Uframe V U'
  have hQ₀ := zero_le_one.trans hQ
  let C := 272+10*Cm*(2:ℝ)^31
  let F := 4*(60+Cforce*(2:ℝ)^31)*(320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)
  let J := 180+15*Cg*(2:ℝ)^32
  have hC : 24 ≤ C := (by norm_num : (24:ℝ) ≤ 272).trans
    (le_add_of_nonneg_right (show 0 ≤ 10*Cm*(2:ℝ)^31 by positivity))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hQ₃₁ : Q^31 ≤ Q^48 := pow_le_pow_right₀ hQ (by decide)
  have h48 : 1 ≤ Q^48 := one_le_pow₀ hQ
  have hF : U₁ = F*(Q^48*U) := by dsimp only [U₁,Uforce,U₀,F]; ring
  have hJ' : Uframe ≤ J*(Q^48*U) := by
    calc
      Uframe = J*(Q^31*U) := by dsimp only [Uframe,J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ₃₁ hU) hJ
  have h40 : 40*U ≤ 40*(Q^48*U) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU h48) (by norm_num)
  have hL : V ≤ 40*Q*((F+J+40)*(Q^48*U)) := by
    dsimp only [V]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (add_le_add (add_le_add hF.le hJ') h40).trans_eq (by ring)
  have hV : 0 ≤ V := by dsimp only [V,U₁,Uforce,U₀,Uframe]; positivity
  have hQ₃₃ : Q ≤ Q^33 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 33)
  have hUpper : C*Q^33*V ≤ U' := by
    calc
      _ ≤ C*Q^33*(40*Q*((F+J+40)*(Q^48*U))) := mul_le_mul_of_nonneg_left hL
        (mul_nonneg (zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 24).trans hC)) (pow_nonneg hQ₀ _))
      _ = U' := by dsimp only [U',transverseProfileLogCostConstant,C,F,J]; ring
  exact ⟨hUpper,(mul_le_mul_of_nonneg_right (mul_le_mul hC hQ₃₃ hQ₀
    (zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 24).trans hC))) hV).trans hUpper⟩

end ChaplyginBlowup.Acoustic
