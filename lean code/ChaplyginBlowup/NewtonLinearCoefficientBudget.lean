import ChaplyginBlowup.NewtonLinearScaledOrderCost

/-! Combine the strong time-rate estimate and the actual high background
coefficient before converting to the finite-order Newton scale. -/

noncomputable section

namespace ChaplyginBlowup.Newton

theorem exists_newtonLinearOrderCost_of_physicalCoefficients
    {K₀ D₀ A₁ A₂ B₁ B₂ L : ℝ}
    (hK₀ : 0 ≤ K₀) (hD₀ : 0 ≤ D₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hL : 0 ≤ L) (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G freq P : ℝ},
      1 ≤ G → 1 ≤ freq → 1 ≤ P → Real.log freq ≤ G → Real.log P ≤ L*G →
      ∀ (m : ℕ) {K D : ℝ}, let j := b+m
        K ≤ K₀*Real.rpow P (A₁*((j:ℝ)+1)^2)*Real.exp (B₁*((j:ℝ)+1)^6) →
        D ≤ D₀*Real.rpow P (A₂*((j:ℝ)+1)^2)*Real.exp (B₂*((j:ℝ)+1)^6) →
        K*max 2 D*freq^(j+b+2) ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6) := by
  obtain ⟨C,hC,hCost⟩ := exists_newtonLinearScaledOrderCost
    (mul_nonneg hK₀ (add_nonneg zero_le_two hD₀)) hL (add_nonneg hA₁ hA₂) (add_nonneg hB₁ hB₂) b
  refine ⟨C,hC,?_⟩
  intro G freq P hG hf hP hLog hLogP m K D j hK hD
  let u : ℝ := (j:ℝ)+1
  let R (A : ℝ) := Real.rpow P (A*u^2)
  let E (B : ℝ) := Real.exp (B*u^6)
  let f := freq^(j+b+2)
  let W := R A₂*E B₂
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hf₀ : 0 ≤ f := pow_nonneg (zero_le_one.trans hf) _
  have hR₀ (A : ℝ) : 0 ≤ R A := Real.rpow_nonneg hPpos.le _
  have hE₀ (B : ℝ) : 0 ≤ E B := Real.exp_nonneg _
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hP (by positivity))
    (Real.one_le_exp (by positivity))
  have hMax : max 2 D ≤ (2+D₀)*W := by
    have hFirst : 2 ≤ 2*W := le_mul_of_one_le_right zero_le_two hW
    have hSecond : D ≤ D₀*W := hD.trans_eq (mul_assoc _ _ _)
    have hW₀ := zero_le_one.trans hW
    rw [add_mul]
    exact max_le (hFirst.trans (le_add_of_nonneg_right (mul_nonneg hD₀ hW₀)))
      (hSecond.trans (le_add_of_nonneg_left (mul_nonneg zero_le_two hW₀)))
  have hAddR : R A₁*R A₂ = R (A₁+A₂) := by
    dsimp only [R]
    exact (Real.rpow_add hPpos (A₁*u^2) (A₂*u^2)).symm.trans
      (congrArg (Real.rpow P) (add_mul A₁ A₂ (u^2)).symm)
  have hAddE : E B₁*E B₂ = E (B₁+B₂) := by
    dsimp only [E]
    rw [← Real.exp_add,add_mul]
  calc
    _ ≤ (K₀*R A₁*E B₁)*((2+D₀)*W)*f := mul_le_mul_of_nonneg_right
      (mul_le_mul hK hMax (zero_le_two.trans (le_max_left _ _))
        (mul_nonneg (mul_nonneg hK₀ (hR₀ A₁)) (hE₀ B₁))) hf₀
    _ = K₀*(2+D₀)*f*(R A₁*R A₂)*(E B₁*E B₂) := by dsimp only [W]; ring
    _ = K₀*(2+D₀)*f*R (A₁+A₂)*E (B₁+B₂) := by rw [hAddR,hAddE]
    _ ≤ _ := hCost hG hf hP hLog hLogP m

end ChaplyginBlowup.Newton
