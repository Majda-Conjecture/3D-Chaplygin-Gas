import ChaplyginBlowup.PreparedPacketCurvatureFrequency

/-! The logarithmic gate for the actual mass and momentum residual uses
the same quarter frequency that pays the sound and Hessian caps. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem exists_preparedPacket_quarterFrequency_of_logGate
    {freq Ξ U Λ η : ℝ} (hf : 1 ≤ freq) (hΞ : 1 ≤ Ξ) (hU : 0 ≤ U)
    (hΛ : 0 ≤ Λ) (hη : 0 < η)
    (hInv : Real.log η⁻¹ ≤ Λ*Ξ) (hLog : 4*(1+U+Λ+Real.log 12)*Ξ ≤ Real.log freq) :
    ∃ Y : ℝ, 1 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧ Real.exp (U*Ξ) ≤ Y := by
  have hf₀ := zero_lt_one.trans_le hf
  let Y := Real.exp (Real.log freq/4)
  have hY : 1 ≤ Y := Real.one_le_exp (div_nonneg (Real.log_nonneg hf) (by norm_num))
  have hYp : 0 < Y := Real.exp_pos _
  have hY4 : Y^4 = freq := by
    calc
      Y^4 = Real.exp ((4:ℝ)*(Real.log freq/4)) := (Real.exp_nat_mul _ 4).symm
      _ = freq := by rw [show (4:ℝ)*(Real.log freq/4) = Real.log freq by ring,Real.exp_log hf₀]
  have hYle : Y ≤ freq := by
    rw [← hY4]
    simpa only [pow_one] using pow_le_pow_right₀ hY (show 1 ≤ (4:ℕ) by decide)
  have hΞ₀ := zero_le_one.trans hΞ
  have hlog12 : 0 ≤ Real.log (12:ℝ) := Real.log_nonneg (by norm_num)
  have hGate : (1+U+Λ+Real.log 12)*Ξ ≤ Real.log freq/4 := by linarith only [hLog]
  have hCost : Real.exp (U*Ξ) ≤ Y := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (by linarith only [hΛ,hlog12]) hΞ₀).trans hGate)
  have hInvCost : (12:ℝ)/η ≤ Y := by
    have hpos : 0 < (12:ℝ)/η := div_pos (by norm_num) hη
    apply (Real.log_le_log_iff hpos hYp).mp
    dsimp only [Y]
    rw [Real.log_exp,Real.log_div (by norm_num : (12:ℝ) ≠ 0) hη.ne']
    rw [Real.log_inv] at hInv
    have h12 := le_mul_of_one_le_right hlog12 hΞ
    have hMain := (mul_le_mul_of_nonneg_right (show Λ+Real.log 12 ≤ 1+U+Λ+Real.log 12 by linarith only [hU]) hΞ₀).trans hGate
    linarith only [hMain,h12,hInv]
  have hMassGate : 12/freq ≤ η := by
    have h := (div_le_iff₀ hη).mp (hInvCost.trans hYle)
    exact (div_le_iff₀ hf₀).mpr (h.trans_eq (mul_comm _ _))
  have hRemGate : 8/Y ≤ η := by
    have h := (div_le_iff₀ hη).mp hInvCost
    exact (div_le_iff₀ hYp).mpr ((by norm_num : (8:ℝ) ≤ 12).trans (h.trans_eq (mul_comm _ _)))
  exact ⟨Y,hY,hY4,hMassGate,hRemGate,hCost⟩

end ChaplyginBlowup.Acoustic
