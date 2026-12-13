import ChaplyginBlowup.SoundProfileFirstLongitudinalTime
import ChaplyginBlowup.SoundProfileLongitudinalPolynomialCost
import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost

/-! Pay the actual first acoustic drive and the longitudinal symbol
inverse in the common logarithmic budget. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

theorem closedFirstAcousticDriveWordCap_le_exp {Cz H : ℕ → ℝ} (N : ℕ) {U : ℝ}
    (hU : 1 ≤ U) (hCz : ∀ j ≤ N, Cz j ≤ Real.exp U)
    (hH : ∀ j ≤ N, 0 ≤ H j ∧ H j ≤ Real.exp U) :
    closedFirstAcousticDriveWordCap N Cz H ≤ Real.exp ((56+2*((N:ℝ)+1))*U) := by
  let Q := (N:ℝ)+1
  have hU₀ := zero_le_one.trans hU
  have hrange {j : ℕ} (hj : j ≤ N) : ((j+1:ℕ):ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast Nat.add_le_add_right hj 1
  have hcost (j : ℕ) (hj : j < N+1) :
      54*(∑ i ∈ range (j+1), Cz i*H (j-i)) ≤ Real.exp (56*U+Q) := by
    have hterms (i : ℕ) (hi : i < j+1) : Cz i*H (j-i) ≤ Real.exp (2*U) := by
      have hi' := (Nat.le_of_lt_succ hi).trans (Nat.le_of_lt_succ hj)
      have hji := (Nat.sub_le j i).trans (Nat.le_of_lt_succ hj)
      rw [two_mul,Real.exp_add]
      exact mul_le_mul (hCz i hi') (hH (j-i) hji).2 (hH (j-i) hji).1 (Real.exp_nonneg _)
    have hf := (sum_range_le_exp_of_le_exp (j+1) hterms).trans
      (Real.exp_le_exp.mpr (add_le_add le_rfl (hrange (Nat.le_of_lt_succ hj))))
    have h54 : (54:ℝ) ≤ Real.exp (54*U) := by
      have h := mul_le_mul_of_nonneg_left hU (show (0:ℝ) ≤ 54 by norm_num)
      linarith only [h,Real.add_one_le_exp (54*U)]
    have hsum₀ : (∑ i ∈ range (j+1), Cz i*H (j-i)) ≤ Real.exp (2*U+Q) := hf
    -- Only an upper bound on the background prefactor is needed here.
    calc
      _ ≤ 54*Real.exp (2*U+Q) := mul_le_mul_of_nonneg_left hsum₀ (by norm_num)
      _ ≤ Real.exp (54*U)*Real.exp (2*U+Q) := mul_le_mul_of_nonneg_right h54 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold closedFirstAcousticDriveWordCap
  apply (sum_range_le_exp_of_le_exp (N+1) hcost).trans
  apply Real.exp_le_exp.mpr
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hPay := mul_le_mul_of_nonneg_left hU hQ
  push_cast
  change 56*U+Q+Q ≤ (56+2*Q)*U
  nlinarith only [hPay]

/-- The same longitudinal primitive used at the first and all succeeding
orders costs a fixed power of the input cap and one prescribed shift. -/
theorem closedLongitudinalStepArrayBudget_le_exp :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Cs A r H d C B H₂ H₀ U : ℝ} {m₀ : Space} (N : ℕ),
      1 ≤ U → 0 ≤ Cs → A ≤ U → 0 ≤ H → 0 < d → m₀ ≠ 0 →
      0 ≤ r → 0 ≤ C → 0 ≤ B → 0 ≤ H₂ → 0 ≤ H₀ →
      r ≤ Real.exp U → 1+H ≤ Real.exp U → d⁻¹ ≤ Real.exp U → ‖m₀‖⁻¹ ≤ Real.exp U →
      C ≤ Real.exp U → B ≤ Real.exp U → H₂ ≤ Real.exp U → H₀ ≤ Real.exp U →
      let Q := (N:ℝ)+1
      let θ := (2*Q)⁻¹
      let cap := closedLongitudinalStepArrayBudget Cs A r θ H d C B H₂ H₀ m₀
      cap.1 ≤ Real.exp ((C₀+14+Cs*(2:ℝ)^32*Q^15)*U) ∧ cap.2 ≤ Real.exp ((C₀+9)*U) := by
  obtain ⟨C₀,hC₀,estimate⟩ := closedLongitudinalStepArrayBudget_le
  refine ⟨C₀,hC₀,?_⟩
  intro Cs A r H d C B H₂ H₀ U m₀ N hU hCs hAU hH hd hm hr hC hB h₂ h₀
    hrU hHU hdU hmU hCU hBU h₂U h₀U Q θ cap
  obtain ⟨hCost,hRadius⟩ := estimate (K := Real.exp U) (Cs := Cs) (A := A) (θ := θ)
    (Real.one_le_exp (zero_le_one.trans hU)) hH hd hm hr hC hB h₂ h₀ hrU hHU hdU hmU hCU hBU h₂U h₀U
  have hCexp : C₀ ≤ Real.exp (C₀*U) := by
    have h := le_mul_of_one_le_right (zero_le_one.trans hC₀) hU
    linarith only [h,Real.add_one_le_exp (C₀*U)]
  have hShift : Cs*(1+A)*2^16*(θ⁻¹)^15 ≤ Cs*(2:ℝ)^32*Q^15*U := by
    calc
      _ ≤ Cs*(2*U)*(2:ℝ)^16*(2*Q)^15 := by
        rw [show θ⁻¹ = 2*Q from inv_inv _]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hU,hAU]) hCs) (by positivity)) (by positivity)
      _ = _ := by ring
  constructor
  · apply hCost.trans
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (C₀*U)*Real.exp (14*U)*Real.exp (Cs*(2:ℝ)^32*Q^15*U) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCexp (Real.exp_nonneg _))
          (Real.exp_le_exp.mpr hShift) (Real.exp_nonneg _) (by positivity)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  · apply hRadius.trans
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (C₀*U)*Real.exp (9*U) := mul_le_mul_of_nonneg_right hCexp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end ChaplyginBlowup.Acoustic
