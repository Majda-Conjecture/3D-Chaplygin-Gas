import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphs

/-! The solver scale pays the fixed physical and radial parameters.
The quarter-frequency scale is reserved for the stricter perturbative
estimates on the same packet. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_solverScale_pays_parameterCaps
    {freq Ξ E T ε ν a P₀ Yquarter : ℝ}
    (hf : 1 ≤ freq) (hYquarter : 1 ≤ Yquarter) (hQuarter : Yquarter^4 = freq)
    (hLog : E*Ξ ≤ Real.log freq) :
    let Y := Real.exp ((7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5)*(1+Real.log freq))
    let radiusFactor := 1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)
    P₀^276 ≤ Yquarter →
    (T⁻¹ ≤ Real.exp (E*Ξ) ∧ ε⁻¹ ≤ Real.exp (E*Ξ) ∧
      (1-ν)⁻¹ ≤ Real.exp (E*Ξ) ∧ radiusFactor ≤ Real.exp (E*Ξ)) →
    P₀^276 ≤ Y ∧ T⁻¹ ≤ Y ∧ ε⁻¹ ≤ Y ∧ (1-ν)⁻¹ ≤ Y ∧ radiusFactor ≤ Y := by
  intro Y radiusFactor hP hOuter
  have hG : 0 ≤ 1+Real.log freq := add_nonneg zero_le_one (Real.log_nonneg hf)
  have hB : 1 ≤ 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5 := by
    have hNonneg := Real.log_nonneg (le_max_left (1:ℝ) preparedPacketClosedGraphDerivativeConstant)
    linarith only [hNonneg]
  have hFreq : freq ≤ Y := calc
    _ = Real.exp (Real.log freq) := (Real.exp_log (zero_lt_one.trans_le hf)).symm
    _ ≤ Real.exp (1+Real.log freq) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_left hG hB)
  have hCap : Real.exp (E*Ξ) ≤ Y :=
    ((Real.exp_le_exp.mpr hLog).trans_eq (Real.exp_log (zero_lt_one.trans_le hf))).trans hFreq
  have hPay : Yquarter ≤ Y := ((le_self_pow₀ hYquarter (by decide : 4 ≠ 0)).trans_eq hQuarter).trans hFreq
  exact ⟨hP.trans hPay,hOuter.1.trans hCap,hOuter.2.1.trans hCap,hOuter.2.2.1.trans hCap,
    hOuter.2.2.2.trans hCap⟩

end ChaplyginBlowup.Acoustic
