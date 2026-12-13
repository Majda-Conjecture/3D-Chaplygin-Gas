import ChaplyginBlowup.OuterStageLogFrequency

/-! The scheduled order pays both the history estimate and the spatial
center remainder at the same layer frequency. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

/-- The constants multiplying the same measured profile cost can be
included in the fixed schedule before the Mach number is selected. -/
theorem outer_packet_history_and_center_frequency_of_scheduled_cost
    {z κ C E U L : ℝ} (j : ℕ) (hx : 1 ≤ outerFastScale z j)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hU : 1 ≤ U) (cost : U ≤ E*outerFastScale z j)
    (history : (4*κ)*E ≤ L) (center : (4*(Real.log 12+2*C))*E ≤ L)
    (scheduled : L ≤ Real.sqrt (Real.sqrt (outerFastScale z j))) :
    let f := outerLayerFrequency z j
    let y := outerFastScale z j
    κ*U ≤ Real.log f/4 ∧ 12*(Real.exp (C*U))^2 ≤ Real.exp (y^(3/2:ℝ)/4) := by
  intro f y
  have paidHistory := outer_log_frequency_pays_scheduled_cost j hx
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hκ) cost history scheduled
  have hLog : 0 ≤ Real.log (12:ℝ) := Real.log_nonneg (by norm_num)
  have paidCenter := outer_log_frequency_pays_scheduled_cost j hx
    (show 0 ≤ 4*(Real.log 12+2*C) by positivity) cost center scheduled
  have logCenter : Real.log 12+2*(C*U) ≤ Real.log f/4 := by
    have costLog := le_mul_of_one_le_right hLog hU
    change 4*(Real.log 12+2*C)*U ≤ Real.log f at paidCenter
    nlinarith only [paidCenter,costLog]
  refine ⟨by linarith only [paidHistory],?_⟩
  calc
    _ = Real.exp (Real.log 12+2*(C*U)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 12),pow_two,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log f/4) := Real.exp_le_exp.mpr logCenter
    _ = _ := by
      change Real.exp (Real.log (Real.exp (y^(3/2:ℝ)))/4) = _
      rw [Real.log_exp]

end ChaplyginBlowup.Seed
