import ChaplyginBlowup.SoundProfileStageInputWidening

/-! The last fixed time shift in the finite coefficient estimate. One
common exponential pays the prefactor and the space radius, while the
sixteenth-order exponent is paid by the smaller background budget. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem finiteProfileTimeShift_to_outputWeight :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {U UA A r B : ℝ},
      1 ≤ UA → UA ≤ U → 0 ≤ A → 1+A ≤ UA → 1 ≤ r → r ≤ Real.exp U →
      0 ≤ B → B ≤ Real.exp U → ∀ (m l : ℕ), l ≤ 3 →
      B*weight (m+l) A r ≤ Real.exp (C*U)*weight m (2*UA) (Real.exp (C*U)) := by
  obtain ⟨D,hD,pay⟩ := lemma_3_4
  let C := 4+D*(4:ℝ)^16
  have hDu : 0 ≤ D*(4:ℝ)^16 := mul_nonneg hD.le (by positivity)
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 4).trans (le_add_of_nonneg_right hDu)
  refine ⟨C,hC,?_⟩
  intro U UA A r B hUA hAU hA hAA hr hrU hB hBU m l hl
  have hU := zero_le_one.trans (hUA.trans hAU)
  have hr₀ := zero_le_one.trans hr
  have hR : 0 ≤ weight m (A+(1+A)) r := by unfold weight; positivity
  have hR' : r ≤ Real.exp (C*U) := hrU.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left hU hC))
  have hA' : A+(1+A) ≤ 2*UA := by linarith only [hAA]
  have hWeight := weight_le_of_parameters hA' hr₀ hR' m
  have hL : (l:ℝ) ≤ 3 := by exact_mod_cast hl
  have h4 : (1+(l:ℝ))^16 ≤ (4:ℝ)^16 := pow_le_pow_left₀ (by positivity) (by linarith only [hL]) _
  have hShift' := (pay m l A 0 r 1 hA le_rfl hr zero_lt_one le_rfl).1
  simp only [zero_mul,Real.exp_zero,one_mul,inv_one,one_pow,mul_one,add_zero] at hShift'
  have hShift : weight (m+l) A r ≤ r^l*Real.exp (D*(1+A)*(1+(l:ℝ))^16)*
      weight m (A+(1+A)) r := hShift'
  have hr₃ : r^l ≤ Real.exp (3*U) := by
    calc
      _ ≤ (Real.exp U)^l := pow_le_pow_left₀ hr₀ hrU _
      _ = Real.exp ((l:ℝ)*U) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL hU)
  have hTerm : D*(1+A)*(1+(l:ℝ))^16 ≤ (D*4^16)*U := by
    calc
      _ ≤ D*U*(4:ℝ)^16 := mul_le_mul (mul_le_mul_of_nonneg_left (hAA.trans hAU) hD.le)
        h4 (by positivity) (mul_nonneg hD.le hU)
      _ = _ := by ring
  have hPrefactor : B*(r^l*Real.exp (D*(1+A)*(1+(l:ℝ))^16)) ≤ Real.exp (C*U) := by
    calc
      _ ≤ Real.exp U*(Real.exp (3*U)*Real.exp ((D*4^16)*U)) := mul_le_mul hBU
        (mul_le_mul hr₃ (Real.exp_le_exp.mpr hTerm) (Real.exp_nonneg _) (Real.exp_nonneg _))
        (mul_nonneg (pow_nonneg hr₀ _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; dsimp only [C]; ring
  calc
    _ ≤ B*(r^l*Real.exp (D*(1+A)*(1+(l:ℝ))^16)*weight m (A+(1+A)) r) :=
      mul_le_mul_of_nonneg_left hShift hB
    _ = (B*(r^l*Real.exp (D*(1+A)*(1+(l:ℝ))^16)))*weight m (A+(1+A)) r := by ring
    _ ≤ _ := mul_le_mul hPrefactor hWeight hR (Real.exp_nonneg _)

/-- The fixed-order readout of the exponential radius and derivative weight.
The factorial contribution is displayed before the frequency is picked. -/
theorem finiteProfileOutputWeight_fixedOrder {U A : ℝ} (hA : A ≤ U) (m : ℕ) :
    Real.exp U*weight m A (Real.exp U) ≤
      Real.exp (U*(1+(m:ℝ)+(m:ℝ)^16)+2*Real.log (m.factorial:ℝ)) := by
  have hF : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h₀ : ((m.factorial:ℝ)^2) = Real.exp (2*Real.log (m.factorial:ℝ)) := by
    rw [two_mul,Real.exp_add,Real.exp_log hF,pow_two]
  unfold weight
  rw [h₀,← Real.exp_nat_mul]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hA (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 16)]

end ChaplyginBlowup.Acoustic
