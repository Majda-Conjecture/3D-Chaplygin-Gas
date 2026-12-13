import ChaplyginBlowup.FirstPacketParentTimeBudget
import ChaplyginBlowup.FirstPacketCurvaturePrefrequencyCosts

/-! The original Mach and parent-window scales pay the logarithmic time
input in the signed-curvature coefficient costs. -/

noncomputable section
namespace ChaplyginBlowup.Seed

/-- The actual selected seed has X at least 12000, so the weaker threshold
seven below is automatic. No separate logarithmic time cap is needed. -/
theorem first_packet_parent_log_time_le_scale {μ Rm L T : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hRm : 0 < Rm) (hL : 1 ≤ L) (hT : 0 ≤ T) :
    let X := μ^(-1/(Rm*L))
    let G := 1+(1+Rm)*Real.log (X^L)
    7 ≤ X → T ≤ 6*X^(-(498:ℝ))/μ → Real.log (1+T) ≤ G := by
  intro X G hX hWindow
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 7).trans hX
  have hUpper : T ≤ 6/μ := hWindow.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 6)
      (Real.rpow_le_one_of_one_le_of_nonpos hX₁ (by norm_num))) hμ.le)
  have hTotal : 1+T ≤ 7/μ := calc
    _ ≤ 1/μ+6/μ := add_le_add ((one_le_div hμ).mpr hμ₁) hUpper
    _ = _ := by rw [← add_div]; norm_num
  have logMach : -Real.log μ = Rm*Real.log (X^L) := by
    rw [Real.log_rpow (zero_lt_one.trans_le hX₁)]
    dsimp only [X]
    rw [Real.log_rpow hμ]
    field_simp [hRm.ne',(zero_lt_one.trans_le hL).ne']
  have logSeven : Real.log 7 ≤ Real.log (X^L) := Real.log_le_log
    (by norm_num) (hX.trans (Real.self_le_rpow_of_one_le hX₁ hL))
  calc
    _ ≤ Real.log (7/μ) := Real.log_le_log (by linarith only [hT]) hTotal
    _ = Real.log 7+Rm*Real.log (X^L) := by
      rw [Real.log_div (by norm_num : (7:ℝ) ≠ 0) hμ.ne',sub_eq_add_neg,logMach]
    _ ≤ G := by dsimp only [G]; linarith only [logSeven]

/-- Instantiate Lu's coefficient-cost theorem on the original Mach/window
scales. The logarithmic time assumption is now supplied by those scales. -/
theorem first_packet_actual_curvature_prefrequency_costs
    {μ T Rm L Cflow Cw Csp price Cprofile U : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hT : 0 ≤ T) (hRm : 0 < Rm) (hL : 1 ≤ L)
    (hFlow : 0 ≤ Cflow) (hW : 0 ≤ Cw) (hSp : 0 ≤ Csp) (hPrice : 0 ≤ price) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let slope := (1+Rm)*L
    let G := 1+(1+Rm)*Real.log (X^L)
    let K := Real.exp (Cflow*G)
    let Λ := 1+Real.log (1+T)+Real.log K+Cw*G
    let B := μ⁻¹*Real.exp (Csp*Λ)
    let Uerr := price*U+Csp*Λ+8*z+Real.log (max 1 (2*Real.pi))
    let c := Csp*(2+Cflow+Cw)
    7 ≤ X → T ≤ 6*X^(-(498:ℝ))/μ → U ≤ Cprofile*z →
      Real.log B ≤ (Rm*L+c*(1+slope))*(1+Real.log X) ∧
      Uerr ≤ (price*Cprofile+c*(1+4*slope)+8+Real.log (max 1 (2*Real.pi)))*z := by
  intro X z slope G K Λ B Uerr c hX hWindow hU
  exact first_packet_curvature_prefrequency_costs hμ
    ((by norm_num : (1:ℝ) ≤ 7).trans hX) hRm (zero_lt_one.trans_le hL) rfl
    hFlow hW hSp hPrice (first_packet_parent_log_time_le_scale hμ hμ₁ hRm hL hT hX hWindow) hU

end ChaplyginBlowup.Seed
