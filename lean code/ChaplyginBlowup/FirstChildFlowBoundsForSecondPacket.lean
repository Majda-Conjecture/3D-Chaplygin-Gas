import ChaplyginBlowup.FirstPacketFlowCostForNextInverse

/-! The first child's scheduled flow constants fit the second packet's
fixed-scale bounds. Both estimates apply to the already selected radius
and the logarithmic bound carried by the actual particle flow. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

theorem first_child_flow_bounds_for_second_packet
    {z B Cweight Corder R : ℝ} (hz : 1 ≤ z) (hB : 0 ≤ B)
    (hWeight : 0 ≤ Cweight) (hOrder : 1 ≤ Corder) (hR : 0 < R)
    (paid : 16*(1+Corder*(1+(Cweight+B+3))) ≤ (outerFastScale z 1)^(1/8:ℝ))
    (radius : Real.log R ≤ 2*(outerFastScale z 1)^(7/8:ℝ)) :
    B*(1+Real.log (outerLayerFrequency z 0)) ≤ 2*(1+z^2) ∧
      R ≤ Real.exp (2*z^2) := by
  have hCost : B ≤ 16*(1+Corder*(1+(Cweight+B+3))) := by
    have hComparison : B ≤ Corder*(1+(Cweight+B+3)) :=
      (show B ≤ 1+(Cweight+B+3) by linarith only [hWeight]).trans
        (le_mul_of_one_le_left (by positivity) hOrder)
    linarith only [hComparison,hB]
  have hScale : 1 ≤ outerFastScale z 1 := by
    change 1 ≤ z^2
    exact one_le_pow₀ hz
  have hRadius : (outerFastScale z 1)^(7/8:ℝ) ≤ z^2 := by
    change (z^2)^(7/8:ℝ) ≤ z^2
    exact (Real.rpow_le_rpow_of_exponent_le hScale (by norm_num : (7:ℝ)/8 ≤ 1)).trans_eq
      (Real.rpow_one _)
  refine ⟨(first_packet_logflow_cost_for_next_inverse hz (hCost.trans paid)).2,?_⟩
  apply (Real.log_le_iff_le_exp hR).mp
  exact radius.trans (mul_le_mul_of_nonneg_left hRadius zero_le_two)

end ChaplyginBlowup.Seed
