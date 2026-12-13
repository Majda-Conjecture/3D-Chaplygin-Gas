import ChaplyginBlowup.OuterPacketComparisonFrequency
import ChaplyginBlowup.SecondPacketCompletedPrefixCost

/-! Pay the actual second layer's finite-profile and old-interval
constants with the original frequency and original amplitude decay. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem log_second_packet_frequency_eq {z : ℝ} (hz : 0 ≤ z) :
    Real.log (outerLayerFrequency z 1) = z^3 := by
  rw [outerLayerFrequency,Real.log_exp]
  change (z^2)^(3/2:ℝ) = z^3
  rw [← Real.rpow_natCast z 2,← Real.rpow_mul hz]
  norm_num

set_option maxHeartbeats 11000000 in
/-- The old interval retains the manuscript's exponentially small
leading amplitude at exactly the frequency used for the profile cost. -/
theorem eventually_second_packet_history_and_center_cost
    (E κ C : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    ∀ᶠ z : ℝ in atTop, ∀ {U L α : ℝ} (q : ℕ),
    let f := outerLayerFrequency z 1
    1 ≤ U → U ≤ E*z^2 → 0 < α → Real.log α ≤ -(z^4)/32 →
    (4*κ)*E ≤ L → (4*(Real.log 12+2*C))*E ≤ L →
    (q:ℝ) ≤ L → L ≤ Real.sqrt z →
    κ*U ≤ Real.log f/4 ∧ 12*(Real.exp (C*U))^2 ≤ f^(1/4:ℝ) ∧
      Real.log α+((q:ℝ)+2)*Real.log f ≤ -(κ*U) := by
  filter_upwards [eventually_ge_atTop ((64:ℝ)^2)] with z hz
  intro U L α q f hU cost _hα decay history center hq hL
  have z1 : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 64^2).trans hz
  have z₀ := zero_le_one.trans z1
  have square : outerFastScale z 1 = z^2 := rfl
  have logF : Real.log f = z^3 := log_second_packet_frequency_eq z₀
  have clock : Real.sqrt (Real.sqrt (outerFastScale z 1)) = Real.sqrt z := by
    rw [square,Real.sqrt_sq z₀]
  obtain ⟨hHist,hCenter⟩ := outer_packet_history_and_center_frequency_of_scheduled_cost 1
    (square.symm ▸ one_le_pow₀ z1) hκ hC hU (square.symm ▸ cost)
    history center (clock.symm ▸ hL)
  have centerPow : Real.exp ((outerFastScale z 1)^(3/2:ℝ)/4) = f^(1/4:ℝ) := by
    dsimp only [f,outerLayerFrequency]
    rw [← Real.exp_mul,div_eq_mul_inv]
    norm_num
  have hSqrt : 64 ≤ Real.sqrt z := (Real.le_sqrt (by norm_num) z₀).mpr hz
  have hMul : 64*Real.sqrt z ≤ z := calc
    _ ≤ Real.sqrt z*Real.sqrt z := mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg z)
    _ = _ := by rw [← pow_two,Real.sq_sqrt z₀]
  have reserve : (q:ℝ)+2+1/4 ≤ z/32 := by
    linarith only [hMul,hq.trans hL,hSqrt]
  have old : ((q:ℝ)+2)*Real.log f+Real.log f/4 ≤ z^4/32 := by
    rw [logF]
    have paid := mul_le_mul_of_nonneg_right reserve (pow_nonneg z₀ 3)
    linarith only [paid,show z/32*z^3 = z^4/32 by ring]
  exact ⟨hHist,hCenter.trans_eq centerPow,by linarith only [decay,old,hHist]⟩

end ChaplyginBlowup.Seed
