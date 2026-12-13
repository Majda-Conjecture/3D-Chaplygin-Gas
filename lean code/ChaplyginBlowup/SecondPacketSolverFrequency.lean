import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.PreparedPacketResidualGeneralSoundFrequency

/-! The actual second Newton frequency pays the fixed radial and signed
curvature constants, including the correction radius's prescribed power. -/

noncomputable section
open Filter
namespace ChaplyginBlowup.Seed
open Acoustic

theorem eventually_second_packet_solver_frequency (E η : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop,
    let f := outerLayerFrequency z 1
    let Y := Real.exp (Real.log f/4)
    2 ≤ f ∧ 1 ≤ Y ∧ Y^4 = f ∧ 12/f ≤ η ∧ 8/Y ≤ η ∧
      ∀ P : ℝ, 1 ≤ P → P ≤ Real.exp (E*z^2) → P^276 ≤ Y := by
  let L := 2+12/η+8/η
  have h12 : 0 ≤ 12/η := by positivity
  have h8 : 0 ≤ 8/η := by positivity
  have lCap : (2:ℝ) ≤ L ∧ 12/η ≤ L ∧ 8/η ≤ L := by
    unfold L
    exact ⟨by linarith only [h12,h8],by linarith only [h8],by linarith only [h12]⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (4*L) (4*276*E)))] with z hz
  intro f Y
  have hz₁ : 1 ≤ z := (le_max_left _ _).trans hz
  have hz₀ := zero_le_one.trans hz₁
  have hfLog : Real.log f = z^3 := log_second_packet_frequency_eq hz₀
  have hf₀ : 0 < f := Real.exp_pos _
  have payL : L ≤ Y := by
    have cost : 4*L ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
    have hzPow : z ≤ z^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ 3)
    have price : L ≤ Real.log f/4 := by rw [hfLog]; linarith only [cost,hzPow]
    exact price.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hY : 1 ≤ Y := one_le_two.trans (lCap.1.trans payL)
  have hYpow : Y^4 = f := by
    unfold Y
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show 4*(Real.log f/4) = Real.log f by ring,Real.exp_log hf₀]
  have hYf : Y ≤ f := by
    rw [← hYpow]
    exact le_self_pow₀ hY (by decide)
  have mass : 12/f ≤ η := (div_le_iff₀ hf₀).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hη).mp (lCap.2.1.trans (payL.trans hYf)))
  have moment : 8/Y ≤ η := (div_le_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hη).mp (lCap.2.2.trans payL))
  refine ⟨lCap.1.trans (payL.trans hYf),hY,hYpow,mass,moment,?_⟩
  intro P hP hPcap
  have price : (4*276*E)*z^2 ≤ z*z^2 :=
    mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans hz) (sq_nonneg z)
  calc
    _ ≤ (Real.exp (E*z^2))^276 := pow_le_pow_left₀ (zero_le_one.trans hP) hPcap _
    _ = Real.exp (276*E*z^2) := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    _ ≤ Y := by
      unfold Y
      rw [hfLog]
      exact Real.exp_le_exp.mpr (by linarith only [price])

end ChaplyginBlowup.Seed
