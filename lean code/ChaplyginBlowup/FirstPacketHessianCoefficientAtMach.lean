import ChaplyginBlowup.FirstPacketHessianRemainderCost
import ChaplyginBlowup.OuterPacketQuarterFrequencyBudget

/-! Convert the pre-frequency error coefficient to the exact input of
the prepared trial neighborhood at the manuscript's chosen frequency. -/

noncomputable section

namespace ChaplyginBlowup.Seed

/-- If the common logarithmic cost is at most \(D u\), the full Hessian
remainder coefficient fits in the quarter-power/selected-frequency
budget, with a single threshold for every layer. -/
theorem eventually_firstPacket_hessian_coefficient_fits_quarter_scale
    (D η : ℝ) (hη : 0 < η) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ n : ℕ,
      let u := outerFastScale z n
      let f := Acoustic.outerLayerFrequency z n
      let Y := Real.exp (u^(3/2:ℝ)/4)
      1 ≤ Y ∧ Y^4 = f ∧ 12/f ≤ η ∧ 8/Y ≤ η ∧
      ∀ {U C : ℝ}, 1 ≤ U → U ≤ D*u → C ≤ 103*(Real.exp U)^7 → C ≤ Y := by
  obtain ⟨z₀,hz₀,budget⟩ := exists_outer_packet_quarter_frequency_budget
    ((7+Real.log 103)*D) η hη
  refine ⟨z₀,hz₀,?_⟩
  intro z hz n u f Y
  obtain ⟨hY,hFreq,hPay,hF,hYgate⟩ := budget z hz n
  refine ⟨hY,hFreq,hF,hYgate,?_⟩
  intro U C hU hDU hC
  have hL₀ : 0 ≤ Real.log (103:ℝ) := Real.log_nonneg (by norm_num)
  have hL₁ : Real.log (103:ℝ) ≤ Real.log 103*U := le_mul_of_one_le_right hL₀ hU
  have hExpr : 103*(Real.exp U)^7 = Real.exp (Real.log 103+7*U) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 103),
      show 7*U = ((7:ℕ):ℝ)*U from rfl,Real.exp_nat_mul]
  have hRate : Real.log 103+7*U ≤ ((7+Real.log 103)*D)*u := calc
    _ ≤ (7+Real.log 103)*U := by linarith only [hL₁]
    _ ≤ (7+Real.log 103)*(D*u) := mul_le_mul_of_nonneg_left hDU (by positivity)
    _ = _ := by ring
  exact (hC.trans_eq hExpr).trans ((Real.exp_le_exp.mpr hRate).trans hPay)

end ChaplyginBlowup.Seed
