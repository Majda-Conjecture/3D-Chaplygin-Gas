import ChaplyginBlowup.DerivativeWeight

/-! The finite-order factor of the weighted linear estimate is absorbed
into the manuscript's radius loss. The bound is uniform in the order. -/

noncomputable section

namespace ChaplyginBlowup.Newton

open DerivativeWeight

set_option maxHeartbeats 7600000 in
theorem exists_newton_finiteOrderLoss {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ {G freq a δ : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → 1 ≤ a → 0 < δ → a+δ ≤ 2 →
      ∀ (m l : ℕ), l ≤ 2 →
      Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*weight (m+l) (a*G) freq ≤
        Real.exp (L*G*(δ⁻¹)^15)*weight m ((a+δ)*G) freq := by
  obtain ⟨K,hK,hShift⟩ := lemma_3_4
  let L₀ := K*(3+2*C)^16*(3:ℝ)^16
  let L := 2+L₀
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  refine ⟨L,by dsimp only [L]; linarith only [hL₀],?_⟩
  intro G freq a δ hG hFreq hLog ha hδ hRange m l hl
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hδ₁ : δ ≤ 1 := by linarith only [ha,hRange]
  have ha₂ : a ≤ 2 := by linarith only [hδ,hRange]
  let D := 1+a*G+2*C*G
  let θ := δ*G/D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD₀ : G ≤ D := by
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_right ha hG₀,mul_nonneg (mul_nonneg zero_le_two hC) hG₀]
  have hD₁ : D ≤ (3+2*C)*G := by
    dsimp only [D]
    linarith only [hG,mul_le_mul_of_nonneg_right ha₂ hG₀]
  have hθ : 0 < θ := div_pos (mul_pos hδ (zero_lt_one.trans_le hG)) hD
  have hθ₁ : θ ≤ 1 := (div_le_one hD).2
    (((mul_le_mul_of_nonneg_right hδ₁ hG₀).trans_eq (one_mul _)).trans hD₀)
  have hθinv : θ⁻¹ ≤ (3+2*C)*δ⁻¹ := by
    change (δ*G/D)⁻¹ ≤ _
    rw [inv_div]
    apply (div_le_iff₀ (mul_pos hδ (zero_lt_one.trans_le hG))).2
    calc
      D ≤ (3+2*C)*G := hD₁
      _ = (3+2*C)*((δ⁻¹*δ)*G) := by rw [inv_mul_cancel₀ hδ.ne',one_mul]
      _ = _ := by ring
  have hRadius : a*G+θ*(1+a*G+2*C*G) = (a+δ)*G := by
    change a*G+(δ*G/D)*D = _
    rw [div_mul_cancel₀ _ hD.ne']
    ring
  have hDegree : C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6 ≤ (2*C*G)*((m:ℝ)+1)^15 := by
    let j := (m:ℝ)+1
    have hj : 1 ≤ j := le_add_of_nonneg_left (by positivity : 0 ≤ (m:ℝ))
    have h₂ : j^2 ≤ j^15 := pow_le_pow_right₀ hj (by norm_num)
    have h₆ : j^6 ≤ j^15 := pow_le_pow_right₀ hj (by norm_num)
    change C*G*j^2+C*j^6 ≤ (2*C*G)*j^15
    calc
      _ ≤ C*G*j^15+C*j^15 :=
        add_le_add (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC hG₀))
          (mul_le_mul_of_nonneg_left h₆ hC)
      _ ≤ C*G*j^15+C*G*j^15 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hG)
          (pow_nonneg (zero_le_one.trans hj) _))
      _ = _ := by ring
  have hl' : (l:ℝ) ≤ 2 := by exact_mod_cast hl
  have hCost : K*D*(1+(l:ℝ))^16*(θ⁻¹)^15 ≤ L₀*G*(δ⁻¹)^15 := calc
    _ ≤ K*((3+2*C)*G)*(3:ℝ)^16*((3+2*C)*δ⁻¹)^15 := by
      have hPow : (1+(l:ℝ))^16 ≤ (3:ℝ)^16 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hl']) _
      have hInvPow := pow_le_pow_left₀ (inv_nonneg.mpr hθ.le) hθinv 15
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hD₁ hK.le) hPow (by positivity) (by positivity))
        hInvPow (by positivity) (by positivity)
    _ = _ := by dsimp only [L₀]; ring
  have hS : freq^l ≤ Real.exp (2*G*(δ⁻¹)^15) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hFreq),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h₀ : (l:ℝ)*Real.log freq ≤ 2*G :=
      (mul_le_mul_of_nonneg_right hl' (Real.log_nonneg hFreq)).trans
        (mul_le_mul_of_nonneg_left hLog zero_le_two)
    have h₁ : 1 ≤ (δ⁻¹)^15 := one_le_pow₀ ((one_le_inv₀ hδ).2 hδ₁)
    exact h₀.trans (le_mul_of_one_le_right (mul_nonneg zero_le_two hG₀) h₁)
  have hw : 0 ≤ weight (m+l) (a*G) freq := by
    unfold weight
    positivity
  have hw' : 0 ≤ weight m ((a+δ)*G) freq := by
    unfold weight
    positivity
  have hBase := (hShift m l (a*G) (2*C*G) freq θ (by positivity) (by positivity)
    hFreq hθ hθ₁).1
  rw [hRadius] at hBase
  change _ ≤ freq^l*Real.exp (K*D*(1+(l:ℝ))^16*(θ⁻¹)^15)*weight m ((a+δ)*G) freq at hBase
  calc
    _ ≤ Real.exp ((2*C*G)*((m:ℝ)+1)^15)*weight (m+l) (a*G) freq :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hDegree) hw
    _ ≤ _ := hBase
    _ ≤ Real.exp (2*G*(δ⁻¹)^15)*Real.exp (L₀*G*(δ⁻¹)^15)*weight m ((a+δ)*G) freq :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hS (Real.exp_le_exp.mpr hCost) (Real.exp_nonneg _) (Real.exp_nonneg _)) hw'
    _ = _ := by
      rw [← Real.exp_add,show 2*G*(δ⁻¹)^15+L₀*G*(δ⁻¹)^15 = L*G*(δ⁻¹)^15 by
        dsimp only [L]; ring]

end ChaplyginBlowup.Newton
