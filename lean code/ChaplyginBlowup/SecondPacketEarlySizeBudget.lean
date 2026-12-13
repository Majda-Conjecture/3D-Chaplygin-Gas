import ChaplyginBlowup.SecondPacketLabelCapGrowth
import ChaplyginBlowup.OuterSummationBounds

/-! The old and short early windows are exponentially small relative
to the same target peak at the actual second-layer scale. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem second_packet_tilt_growth_rate {z β σ : ℝ} (hσ : 0 < σ) (hsq : σ^2 = β)
    (tilt : β*(z^4)^2 ≤ 2) : (1/8:ℝ)*z^4 ≤ 1/(4*σ) := by
  have hSlope : σ*z^4 ≤ 2 := by
    by_contra! H
    have hs := pow_lt_pow_left₀ H (by norm_num : (0:ℝ) ≤ 2) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,hsq] at hs
    norm_num at hs
    linarith only [hs,tilt]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hσ)).mpr
  linarith only [hSlope, show (1/8:ℝ)*z^4*(4*σ) = (σ*z^4)/2 by ring]

private theorem eventually_fourth_power_pays_prefactor (A : ℝ) (n : ℕ) :
    ∀ᶠ z : ℝ in atTop, A*(z^n*Real.exp (-(z^4)/32)) ≤ 1 := by
  have lim := (stretched_exponential_dominates_power (r := 4) (c := 1/32)
    (by norm_num) (by norm_num) (n:ℝ)).const_mul A
  rw [mul_zero] at lim
  exact (lim.eventually_lt_const zero_lt_one).mono fun z hz => by
    simpa only [Real.rpow_natCast,Real.rpow_ofNat,show -(1/32:ℝ)*z^4 = -(z^4)/32 by ring] using hz.le

set_option maxHeartbeats 12500000 in
theorem eventually_second_packet_early_size_budget (A D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ z : ℝ in atTop, ∀ {P Θ σ : ℝ}, 0 ≤ P → 0 ≤ Θ → Θ ≤ 4*z^12 →
      P ≤ A*Real.exp (D*z^(7/4:ℝ)) → (1/8:ℝ)*z^4 ≤ 1/(4*σ) →
      4*Θ*(2*P^36)*Real.exp (-(1/(4*σ))) ≤ Real.exp (-(z^4)/32) ∧
      8232*Real.exp 9*Θ^5*Real.exp (-(1/(4*σ))) ≤ Real.exp (-(z^4)/32) := by
  let C₁ := 32*A^36
  let C₂ := 8232*Real.exp 9*4^5
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.sqrt (576*D)),
    eventually_fourth_power_pays_prefactor C₁ 12,eventually_fourth_power_pays_prefactor C₂ 60]
    with z hz large paid₁ paid₂
  intro P Θ σ p₀ hΘ theta hp rate
  have z₀ : 0 ≤ z := zero_le_one.trans hz
  have hpower : z^(7/4:ℝ) ≤ z^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have growth : 36*D*z^(7/4:ℝ) ≤ z^4/16 := calc
    _ ≤ 36*D*z^2 := mul_le_mul_of_nonneg_left hpower (by positivity)
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg (576*D)) large 2
      rw [Real.sq_sqrt (by positivity)] at h
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z)]
  have powered : P^36 ≤ A^36*Real.exp (36*D*z^(7/4:ℝ)) := calc
    _ ≤ (A*Real.exp (D*z^(7/4:ℝ)))^36 := pow_le_pow_left₀ p₀ hp 36
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; push_cast; rw [mul_assoc]
  have decay : Real.exp (-(1/(4*σ))) ≤ Real.exp (-(z^4)/8) :=
    Real.exp_le_exp.mpr (by linarith only [rate])
  have f₁ : Real.exp (36*D*z^(7/4:ℝ)-(z^4)/8) ≤
      Real.exp (-(z^4)/32)*Real.exp (-(z^4)/32) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [growth])
  have f₂ : Real.exp (-(z^4)/8) ≤ Real.exp (-(z^4)/32)*Real.exp (-(z^4)/32) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [pow_nonneg z₀ 4])
  constructor
  · calc
      _ ≤ 4*(4*z^12)*(2*(A^36*Real.exp (36*D*z^(7/4:ℝ))))*Real.exp (-(z^4)/8) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left theta (by norm_num))
          (mul_le_mul_of_nonneg_left powered zero_le_two) (by positivity) (by positivity))
          decay (Real.exp_nonneg _) (by positivity)
      _ = C₁*z^12*Real.exp (36*D*z^(7/4:ℝ)-(z^4)/8) := by
        rw [sub_eq_add_neg,Real.exp_add]
        dsimp only [C₁]
        ring
      _ ≤ (C₁*(z^12*Real.exp (-(z^4)/32)))*Real.exp (-(z^4)/32) := by
        refine (mul_le_mul_of_nonneg_left f₁ (by dsimp only [C₁]; positivity)).trans_eq ?_
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le paid₁
  · calc
      _ ≤ 8232*Real.exp 9*(4*z^12)^5*Real.exp (-(z^4)/8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΘ theta 5) (by positivity))
          decay (Real.exp_nonneg _) (by positivity)
      _ = C₂*z^60*Real.exp (-(z^4)/8) := by dsimp only [C₂]; rw [mul_pow,← pow_mul]; ring
      _ ≤ (C₂*(z^60*Real.exp (-(z^4)/32)))*Real.exp (-(z^4)/32) := by
        refine (mul_le_mul_of_nonneg_left f₂ (by dsimp only [C₂]; positivity)).trans_eq ?_
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le paid₂

end ChaplyginBlowup.Seed
