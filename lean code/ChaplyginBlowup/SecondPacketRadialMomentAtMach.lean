import ChaplyginBlowup.FirstPacketLeadingRadialBudget
import ChaplyginBlowup.OuterMachRadialCosts

/-! The second packet's radial moments fit the same fixed-Mach budget on
the entire seed clock, using the second layer's exponential decay. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 6000000 in
theorem eventually_second_packet_radial_moment_at_mach
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Tbudget : ℝ}, 0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
      0 ≤ Tbudget → μ*Tbudget ≤ 1 →
      let ν := (volume : Measure ℝ).restrict (Ioi 0)
      let M := K*Real.exp (-(1/2:ℝ)*z^2)
      ∀ b : ℝ → ℝ,
        eLpNorm b 1 ν ≤ ENNReal.ofReal M → eLpNorm b 4 ν ≤ ENNReal.ofReal M →
        eLpNorm b 1 ν+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm b 4 ν ≤ ENNReal.ofReal (δ*μ^2) := by
  have decay : Tendsto (fun z : ℝ => (2*K)*Real.exp (-(1/4:ℝ)*z^2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat,Real.rpow_zero,one_mul,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 2)
        (by norm_num : (0:ℝ) < 1/4) (0:ℝ)).const_mul (2*K)
  filter_upwards [eventually_ge_atTop (16:ℝ),decay.eventually_lt_const hδ] with z hz tiny
  intro μ Tbudget hμ mach hT clock ν M b h₁ h₄
  let W := z^(3/2:ℝ)
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans hz
  have hz₀ : 0 ≤ z := zero_le_one.trans hz₁
  have w₀ : 0 ≤ W := Real.rpow_nonneg hz₀ _
  have power : 4*W ≤ z^2 := calc
    _ ≤ z^(1/2:ℝ)*W := mul_le_mul_of_nonneg_right
      ((by norm_num [show (16:ℝ)^(1/2:ℝ) = 4 by rw [← Real.sqrt_eq_rpow]; norm_num] :
          (4:ℝ) ≤ (16:ℝ)^(1/2:ℝ)).trans (Real.rpow_le_rpow (by norm_num) hz (by norm_num))) w₀
    _ = _ := by
      dsimp only [W]
      rw [← Real.rpow_add (zero_lt_one.trans_le hz₁),show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two]
  have time : Tbudget ≤ μ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using clock)
  have timeMoment : Tbudget^(3/4:ℝ) ≤ Real.exp ((3/16:ℝ)*W) := calc
    _ ≤ (Real.exp (W/4))^(3/4:ℝ) :=
      Real.rpow_le_rpow hT (time.trans mach) (by norm_num)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have muMoment : (μ^2)⁻¹ ≤ Real.exp (W/2) := calc
    _ = (μ⁻¹)^2 := (inv_pow μ 2).symm
    _ ≤ (Real.exp (W/4))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hμ.le) mach _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have sz : 0 ≤ M := mul_nonneg hK.le (Real.exp_nonneg _)
  have oneTime : 1 ≤ Real.exp ((3/16:ℝ)*W) := Real.one_le_exp (mul_nonneg (by norm_num) w₀)
  have ampl : (1+Tbudget^(3/4:ℝ))*M*(μ^2)⁻¹ ≤ δ := calc
    _ ≤ (2*Real.exp ((3/16:ℝ)*W))*M*Real.exp (W/2) := by
      have h := (add_le_add oneTime timeMoment).trans_eq (two_mul _).symm
      exact mul_le_mul (mul_le_mul_of_nonneg_right h sz) muMoment
        (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
    _ = (2*K)*Real.exp ((11/16:ℝ)*W-(1/2:ℝ)*z^2) := by
      unfold M
      rw [show (11/16:ℝ)*W-(1/2:ℝ)*z^2 =
        ((3/16:ℝ)*W+(-(1/2:ℝ)*z^2))+W/2 by ring,Real.exp_add,Real.exp_add]
      ring
    _ ≤ (2*K)*Real.exp (-(1/4:ℝ)*z^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [power,w₀])) (by positivity)
    _ ≤ δ := tiny.le
  have paid : (1+Tbudget^(3/4:ℝ))*M ≤ δ*μ^2 := by
    rw [← div_eq_mul_inv] at ampl
    exact (div_le_iff₀ (sq_pos_of_pos hμ)).mp ampl
  calc
    _ ≤ ENNReal.ofReal M+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*ENNReal.ofReal M :=
      add_le_add h₁ (by gcongr)
    _ = ENNReal.ofReal ((1+Tbudget^(3/4:ℝ))*M) := by
      rw [add_mul,one_mul,ENNReal.ofReal_add sz (mul_nonneg (Real.rpow_nonneg hT _) sz),
        ENNReal.ofReal_mul (Real.rpow_nonneg hT _),ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal paid

end ChaplyginBlowup.Seed
