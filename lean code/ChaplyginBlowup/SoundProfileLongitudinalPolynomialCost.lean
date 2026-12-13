import ChaplyginBlowup.SoundProfileLongitudinalFromActualInput

/-! Bound the actual longitudinal prefactor and radius used in the
finite recursion before the new frequency is chosen. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
/-- The closed longitudinal step costs fixed powers of the common input
cap, together with its one explicit derivative-weight shift. -/
theorem closedLongitudinalStepArrayBudget_le :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {K Cs A r θ H d C₁ B H₂ H₀ : ℝ} {m₀ : Space},
      1 ≤ K → 0 ≤ H → 0 < d → m₀ ≠ 0 → 0 ≤ r → 0 ≤ C₁ → 0 ≤ B → 0 ≤ H₂ → 0 ≤ H₀ →
      r ≤ K → 1+H ≤ K → d⁻¹ ≤ K → ‖m₀‖⁻¹ ≤ K → C₁ ≤ K → B ≤ K → H₂ ≤ K → H₀ ≤ K →
    let E := Real.exp (Cs*(1+A)*2^16*(θ⁻¹)^15)
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C₁ B H₂ H₀ m₀
    budget.1 ≤ C*K^14*E ∧ budget.2 ≤ C*K^9 := by
  let cS := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖
  let cQ := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖)
  let cP := 3*‖soundFibreEquiv.symm.toContinuousLinearMap‖*(1+3*cS)
  let cA := ‖soundFibreEquiv.toContinuousLinearMap‖*(3*max 1 (2*(2*Real.pi))*cS*cP)
  let cR := 4*(1+3*cQ)
  have hcS : 0 ≤ cS := by dsimp only [cS]; positivity
  have hcQ : 0 ≤ cQ := by dsimp only [cQ]; positivity
  have hcP : 0 ≤ cP := by dsimp only [cP]; positivity
  let C := max 1 (max cA cR)
  refine ⟨C,le_max_left _ _,?_⟩
  intro K Cs A r θ H d C₁ B H₂ H₀ m₀ hK hH hd hm hr hC hB h₂ h₀
    hrK hHK hdK hmK hCK hBK h₂K h₀K E budget
  have hK₀ := zero_le_one.trans hK
  have hpowers {i j : ℕ} (hij : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ hK hij
  have hOne (j : ℕ) : 1 ≤ K^j := one_le_pow₀ hK
  let δ := (‖m₀‖/(1+H))^2
  have hδ : 0 < δ := pow_pos (div_pos (norm_pos_iff.mpr hm) (by positivity)) _
  have hδK : δ⁻¹ ≤ K^4 := by
    have hdiv : (1+H)/‖m₀‖ ≤ K^2 := by
      rw [div_eq_mul_inv,pow_two]
      exact mul_le_mul hHK hmK (by positivity) hK₀
    calc
      δ⁻¹ = ((1+H)/‖m₀‖)^2 := by rw [show δ = (‖m₀‖/(1+H))^2 from rfl,← inv_pow,inv_div]
      _ ≤ (K^2)^2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = K^4 := by ring
  have hscaled : (d*δ)⁻¹ ≤ K^5 := by
    rw [mul_inv_rev]
    calc
      δ⁻¹*d⁻¹ ≤ K^4*K := mul_le_mul hδK hdK (inv_nonneg.mpr hd.le) (by positivity)
      _ = K^5 := by ring
  let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQK : Q ≤ cQ*K^2 := by
    rw [show Q = cQ*B^2 by dsimp only [Q,cQ]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBK 2) hcQ
  let Dp := cS*δ⁻¹*B
  have hDp : 0 ≤ Dp := by dsimp only [Dp]; positivity
  have hDpK : Dp ≤ cS*K^5 := by
    calc
      Dp = cS*(δ⁻¹*B) := by dsimp only [Dp]; ring
      _ ≤ cS*(K^4*K) := mul_le_mul_of_nonneg_left (mul_le_mul hδK hBK hB (by positivity)) hcS
      _ = _ := by ring
  let P := 3*(1+3*Dp*B)*‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPK : P ≤ cP*K^6 := by
    have hProd : Dp*B ≤ cS*K^6 := by
      exact (mul_le_mul hDpK hBK hB (by positivity)).trans_eq (by ring)
    calc
      P = (3*‖soundFibreEquiv.symm.toContinuousLinearMap‖)*(1+3*(Dp*B)) := by dsimp only [P]; ring
      _ ≤ (3*‖soundFibreEquiv.symm.toContinuousLinearMap‖)*(K^6+3*(cS*K^6)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hOne 6) (mul_le_mul_of_nonneg_left hProd (by norm_num))) (by positivity)
      _ = _ := by dsimp only [cP]; ring
  let Dslow := cS*(d*δ)⁻¹*B
  have hSlow : 0 ≤ Dslow := by dsimp only [Dslow]; positivity
  have hSlowK : Dslow ≤ cS*K^6 := by
    calc
      Dslow = cS*((d*δ)⁻¹*B) := by dsimp only [Dslow]; ring
      _ ≤ cS*(K^5*K) := mul_le_mul_of_nonneg_left (mul_le_mul hscaled hBK hB (by positivity)) hcS
      _ = _ := by ring
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hInputs (u : ℝ) (hu : 0 ≤ u) (huK : u ≤ K) : P*(u*(r*E)) ≤ cP*K^8*E := by
    calc
      P*(u*(r*E)) = (P*(u*r))*E := by ring
      _ ≤ ((cP*K^6)*(K*K))*E := mul_le_mul_of_nonneg_right
        (mul_le_mul hPK (mul_le_mul huK hrK hr hK₀) (mul_nonneg hu hr) (by positivity)) hE
      _ = _ := by ring
  have hRad₀ : (1+3*δ⁻¹*Q)*r ≤ (1+3*cQ)*K^9 := by
    have hProduct : δ⁻¹*Q ≤ cQ*K^6 := (mul_le_mul hδK hQK hQ (by positivity)).trans_eq (by ring)
    calc
      _ = (1+3*(δ⁻¹*Q))*r := by ring
      _ ≤ (K^6+3*(cQ*K^6))*K := mul_le_mul
        (add_le_add (hOne 6) (mul_le_mul_of_nonneg_left hProduct (by norm_num))) hrK hr (by positivity)
      _ = (1+3*cQ)*K^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpowers (by decide : 7 ≤ 9)) (by positivity)
  have hRad₁ : (1+3*(d*δ)⁻¹*(C₁*Q))*r ≤ (1+3*cQ)*K^9 := by
    have hProduct : (d*δ)⁻¹*(C₁*Q) ≤ cQ*K^8 := by
      exact (mul_le_mul hscaled (mul_le_mul hCK hQK hQ hK₀) (mul_nonneg hC hQ) (by positivity)).trans_eq (by ring)
    calc
      _ = (1+3*((d*δ)⁻¹*(C₁*Q)))*r := by ring
      _ ≤ (K^8+3*(cQ*K^8))*K := mul_le_mul
        (add_le_add (hOne 8) (mul_le_mul_of_nonneg_left hProduct (by norm_num))) hrK hr (by positivity)
      _ = _ := by ring
  have hK9 : K ≤ K^9 := by simpa only [pow_one] using hpowers (by decide : 1 ≤ 9)
  have hRad : r ≤ (1+3*cQ)*K^9 := hrK.trans
    (hK9.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hcQ])))
  have hC₁ : cA ≤ C := (le_max_left cA cR).trans (le_max_right 1 _)
  have hC₂ : cR ≤ C := (le_max_right cA cR).trans (le_max_right 1 _)
  constructor
  · change ‖soundFibreEquiv.toContinuousLinearMap‖*(3*max 1 (2*(2*Real.pi))*Dslow*
      max (P*(H₂*(r*E))) (P*(H₀*(r*E)))) ≤ _
    have hMax := max_le (hInputs H₂ h₂ h₂K) (hInputs H₀ h₀ h₀K)
    calc
      _ ≤ ‖soundFibreEquiv.toContinuousLinearMap‖*(3*max 1 (2*(2*Real.pi))*(cS*K^6)*(cP*K^8*E)) := by gcongr
      _ = cA*K^14*E := by dsimp only [cA]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (by positivity)) hE
  · have hSum : 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*C₁*
        (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B) = C₁*Q := by
      dsimp only [Q]; ring
    change 4*max ((1+3*(d*δ)⁻¹*(3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*C₁*
      (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)))*r)
      (max ((1+3*δ⁻¹*Q)*r) r) ≤ _
    rw [hSum]
    exact (mul_le_mul_of_nonneg_left (max_le hRad₁ (max_le hRad₀ hRad)) (by norm_num)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₂ (by positivity))

end ChaplyginBlowup.Acoustic
