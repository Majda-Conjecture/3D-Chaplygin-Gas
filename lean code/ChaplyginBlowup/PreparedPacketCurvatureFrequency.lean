import ChaplyginBlowup.PreparedPacketResidualMarginsAtFrequency
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The one logarithmic frequency threshold pays the quarter-frequency
condition for the actual mass, momentum and Hessian errors. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_residual_margins_of_log_threshold
    {freq Ξ U Λ T B Cmass Cmom J E η : ℝ}
    (hf : 1 ≤ freq) (hΞ : 1 ≤ Ξ) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ) (hη : 0 < η)
    (hInv : Real.log η⁻¹ ≤ Λ*Ξ) (hLog : 4*(1+U+Λ+Real.log 12)*Ξ ≤ Real.log freq)
    (hT : 0 ≤ T) (hMass : 0 ≤ Cmass) (hMom : 0 ≤ Cmom) (hJ : 0 ≤ J) (hE : 0 ≤ E)
    (hTcost : T ≤ Real.exp (U*Ξ)) (hBcost : B ≤ Real.exp (U*Ξ))
    (hMcost : Cmass ≤ Real.exp (U*Ξ)) (hMocost : Cmom ≤ Real.exp (U*Ξ))
    (hJcost : J ≤ Real.exp (U*Ξ)) (hEcost : E ≤ Real.exp (U*Ξ)) (N : ℕ) (hN : 6 ≤ N) :
    let M := (freq⁻¹)^N*(Cmass/(1/2))
    let A := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
    T*M ≤ η ∧ (M*J+A)*T^2/Real.pi^2 ≤ η/4 ∧ E*(freq⁻¹+(freq^2)⁻¹)*T^2/Real.pi^2 ≤ η/4 := by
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
  exact preparedPacket_residual_margins_of_quarter_frequency hf hY hY4 hη hMassGate hRemGate
    hT (hTcost.trans hCost) (hBcost.trans hCost) hMass (hMcost.trans hCost)
    hMom (hMocost.trans hCost) hJ (hJcost.trans hCost) hE (hEcost.trans hCost) N hN

end ChaplyginBlowup.Acoustic
