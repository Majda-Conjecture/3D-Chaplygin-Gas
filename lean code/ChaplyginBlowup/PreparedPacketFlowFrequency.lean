import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The fast derivative is retained in the phase graph distortion cost.
The slow time rate pays the one inverse-frequency factor in that cost. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_phaseFlow_frequency_and_distortion {freq T J C₁ C₃ phase : ℝ}
    (hfreq : 1 ≤ freq) (hT : 0 ≤ T) (hJ : 0 ≤ J) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hPhase : 0 ≤ phase)
    (n : ℕ) :
    let A := 2*C₁+(n:ℝ)*C₃
    let rate := 2*freq⁻¹*C₁+(n:ℝ)*(freq⁻¹)^2*C₃
    let K := max 1 (J*(1+(freq*phase)*(rate*T)*Real.exp 1))
    0 ≤ rate ∧ freq*(rate*T) ≤ A*T ∧
      (A*T ≤ freq → rate*T ≤ 1) ∧ K ≤ max 1 (J*(1+(phase*(A*T))*Real.exp 1)) := by
  intro A rate K
  have hfreq₀ := zero_lt_one.trans_le hfreq
  have hinv₀ := inv_nonneg.mpr hfreq₀.le
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  have hInv : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfreq
  have hProduct : freq*rate ≤ A := by
    have hId : freq*rate = 2*C₁+(n:ℝ)*freq⁻¹*C₃ := by
      dsimp only [rate]
      field_simp [hfreq₀.ne']
    rw [hId]
    have hN := mul_le_mul_of_nonneg_left hInv (Nat.cast_nonneg (α := ℝ) n)
    exact add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_right hN hC₃)
  have hCost : freq*(rate*T) ≤ A*T := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hProduct hT
  refine ⟨hRate,hCost,fun h => ?_,?_⟩
  · have hm : (rate*T)*freq ≤ freq := (mul_comm _ _).le.trans (hCost.trans h)
    have hp := (le_div_iff₀ hfreq₀).mpr hm
    simpa only [div_self hfreq₀.ne'] using hp
  · have h := mul_le_mul_of_nonneg_left hCost hPhase
    rw [show phase*(freq*(rate*T)) = (freq*phase)*(rate*T) by ring] at h
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))) hJ)

end ChaplyginBlowup.Acoustic
