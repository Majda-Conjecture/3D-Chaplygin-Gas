import ChaplyginBlowup.LeadingCutoffPhysicalWindow

/-! A common background power pays the actual history, propagation and
physical-cylinder composition constants before the finite induction. -/

noncomputable section

namespace ChaplyginBlowup.Ray

private theorem one_add_le_nextPower {P x : ℝ} (hP : 2 ≤ P) {m : ℕ} (hx : x ≤ P^m) :
    1 + x ≤ P^(m + 1) := by
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  calc
    _ ≤ P^m + P^m := add_le_add (one_le_pow₀ hP₁) hx
    _ = 2 * P^m := (two_mul _).symm
    _ ≤ P * P^m := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := (pow_succ' _ _).symm

theorem leadingCutoff_carleman_cost_le_power
    {P s T Qmax Amax κ J Bder H₀ r : ℝ}
    (hP : 2 ≤ P) (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T ≤ P) (hκ : 0 < κ) (hκP : κ⁻¹ ≤ P)
    (hQ : 0 ≤ Qmax) (hQP : Qmax ≤ P) (hA : 0 ≤ Amax) (hAP : Amax ≤ P)
    (hJ : 0 ≤ J) (hJP : J ≤ P) (hB : 0 ≤ Bder) (hBP : Bder ≤ P)
    (hH : 0 ≤ H₀) (hHP : H₀ ≤ P) (hr : 0 ≤ r) (hrP : r ≤ P) :
    let K := 2 * Real.sqrt s * (1 + Amax * ((s / Real.pi) * Qmax^2 / κ))
    let D₀ := 1 + K * (Real.sqrt s * Amax)
    let K₀ := (1 + J) * max (max 1 D₀) (2 * (K * Real.sqrt s + (T - s)))
    0 ≤ K₀ ∧ K₀ ≤ P^13 ∧ 2 * K₀ * H₀ ≤ P^15 ∧ 2 * r * (1 + K₀ * Bder) ≤ P^17 := by
  intro K D₀ K₀
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hSqrt : Real.sqrt s ≤ P := (Real.sqrt_le_left hP₀).mpr
    ((hsT.trans hT).trans (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (by decide : 1 ≤ 2)))
  have hSPi : s / Real.pi ≤ P :=
    (div_le_self hs (by linarith [Real.pi_gt_three])).trans (hsT.trans hT)
  have hSPi₀ : 0 ≤ s / Real.pi := div_nonneg hs Real.pi_pos.le
  have hTerm : Amax * ((s / Real.pi) * Qmax^2 / κ) ≤ P^5 := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul hAP
      (mul_le_mul (mul_le_mul hSPi (pow_le_pow_left₀ hQ hQP 2) (sq_nonneg _) hP₀)
        hκP (inv_nonneg.mpr hκ.le) (by positivity))
      (by positivity) hP₀
    exact h.trans_eq (by ring)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKP : K ≤ P^8 := by
    have hInner := one_add_le_nextPower hP hTerm
    calc
      _ ≤ P * P * P^6 := mul_le_mul
        (mul_le_mul hP hSqrt (Real.sqrt_nonneg _) hP₀) hInner (by positivity) (by positivity)
      _ = _ := by ring
  have hDP : D₀ ≤ P^11 := by
    have hProd : K * (Real.sqrt s * Amax) ≤ P^10 :=
      (mul_le_mul hKP (mul_le_mul hSqrt hAP hA hP₀) (by positivity) (by positivity)).trans_eq (by ring)
    exact one_add_le_nextPower hP hProd
  have hRestP : 2 * (K * Real.sqrt s + (T - s)) ≤ P^11 := by
    have hKS : K * Real.sqrt s ≤ P^9 :=
      (mul_le_mul hKP hSqrt (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have hTP : T - s ≤ P^9 := (sub_le_self T hs).trans (hT.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hP₁ (by decide : 1 ≤ 9)))
    calc
      _ ≤ P * (P^9 + P^9) := mul_le_mul hP (add_le_add hKS hTP) (by positivity [sub_nonneg.mpr hsT]) hP₀
      _ = P * (2 * P^9) := by ring
      _ ≤ P * (P * P^9) := by gcongr
      _ = _ := by ring
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by positivity) (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hK₀P : K₀ ≤ P^13 := by
    have hOne : 1 + J ≤ P^2 := one_add_le_nextPower (m := 1) hP (by simpa only [pow_one] using hJP)
    have hMax : max (max 1 D₀) (2 * (K * Real.sqrt s + (T - s))) ≤ P^11 :=
      max_le (max_le (one_le_pow₀ hP₁) hDP) hRestP
    exact (mul_le_mul hOne hMax
      (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))) (by positivity)).trans_eq (by ring)
  refine ⟨hK₀, hK₀P, ?_, ?_⟩
  · exact (mul_le_mul (mul_le_mul hP hK₀P hK₀ hP₀) hHP hH (by positivity)).trans_eq (by ring)
  · have hProd : K₀ * Bder ≤ P^14 :=
      (mul_le_mul hK₀P hBP hB (by positivity)).trans_eq (by ring)
    exact (mul_le_mul (mul_le_mul hP hrP hr hP₀) (one_add_le_nextPower hP hProd)
      (by positivity) (by positivity)).trans_eq (by ring)

theorem leadingCutoff_physical_cost_le_power
    {P A μ C CQ HU D rY rQ rU : ℝ}
    (hP : 2 ≤ P) (hExp : Real.exp A ≤ P) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hC : 0 ≤ C) (hCP : C ≤ P) (hCQ : 0 ≤ CQ) (hCQP : CQ ≤ P)
    (hHU : 0 ≤ HU) (hHUP : HU ≤ P^15) (hD : 0 ≤ D) (hDP : D ≤ P)
    (hrY : 0 ≤ rY) (hrYP : rY ≤ P) (hrQ : 0 ≤ rQ) (hrQP : rQ ≤ P)
    (hrU : 0 ≤ rU) (hrUP : rU ≤ P^17) :
    let H₀ := (Real.sqrt C + 1) * (3 * CQ * (μ * HU))
    let R₀ := 2 * (rY * ((D + 1) * (4 * max rQ rU) + 2) * Real.exp A)
    0 ≤ H₀ ∧ H₀ ≤ P^20 ∧ 0 ≤ R₀ ∧ R₀ ≤ P^25 := by
  intro H₀ R₀
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hPm (m : ℕ) (hm : 0 < m) : P ≤ P^m := by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ hm
  have hSqrtP : Real.sqrt C ≤ P := (Real.sqrt_le_left hP₀).mpr (hCP.trans (hPm 2 (by decide)))
  have hSqrt : Real.sqrt C + 1 ≤ P^2 := by
    rw [add_comm]
    exact one_add_le_nextPower (m := 1) hP (by simpa only [pow_one] using hSqrtP)
  have hLP : (4 : ℝ) ≤ P^2 :=
    (show (4 : ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hP 2)
  have hH : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hH₀P : H₀ ≤ P^20 := by
    have hM : μ * HU ≤ P^15 := (mul_le_of_le_one_left hHU hμ₁).trans hHUP
    have h3 : (3 : ℝ) ≤ P^2 := (by norm_num : (3 : ℝ) ≤ 4).trans hLP
    exact (mul_le_mul hSqrt (mul_le_mul (mul_le_mul h3 hCQP hCQ (by positivity)) hM (by positivity)
      (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  have hR : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hMax : max rQ rU ≤ P^17 := max_le (hrQP.trans (hPm 17 (by decide))) hrUP
  have hFourR : 4 * max rQ rU ≤ P^19 := (mul_le_mul hLP hMax
    (hrQ.trans (le_max_left _ _)) (by positivity)).trans_eq (by ring)
  have hD1 : D + 1 ≤ P^2 := by
    rw [add_comm]
    exact one_add_le_nextPower (m := 1) hP (by simpa only [pow_one] using hDP)
  have hProd : (D + 1) * (4 * max rQ rU) ≤ P^21 :=
    (mul_le_mul hD1 hFourR (by positivity) (by positivity)).trans_eq (by ring)
  have hSum : (D + 1) * (4 * max rQ rU) + 2 ≤ P^22 := calc
    _ ≤ P^21 + P^21 := add_le_add hProd (hP.trans (hPm 21 (by decide)))
    _ = 2 * P^21 := (two_mul _).symm
    _ ≤ P * P^21 := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by ring
  have hR₀P : R₀ ≤ P^25 := by
    dsimp only [R₀]
    calc
      _ ≤ P * (P * P^22 * P) :=
        mul_le_mul hP
          (mul_le_mul (mul_le_mul hrYP hSum (by positivity) hP₀)
            hExp (Real.exp_nonneg _) (by positivity))
          (by positivity) hP₀
      _ = _ := by ring
  exact ⟨hH, hH₀P, hR, hR₀P⟩

end ChaplyginBlowup.Ray
