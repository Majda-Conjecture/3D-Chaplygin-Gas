import ChaplyginBlowup.OuterUniformTailBudget

/-! The power comparisons in the fixed-Mach induction. The represented
scale is y_(n+1) and the frequency is the actual outer-layer frequency. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem seed_scale_le_outer_scale {z : ℝ} (hz : 1 ≤ z) (n : ℕ) :
    z ≤ outerFastScale z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change z ≤ (outerFastScale z n)^2
    have h := hz.trans ih
    exact ih.trans (by simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ 2))

/-- The fixed logarithmic seed cost, previous derivative exponent, and
two label scales fit the same y^(1/2) budget. -/
theorem outer_seed_and_parent_array_cost {z C : ℝ} (hz : 1 ≤ z) (hC : 0 ≤ C) (n : ℕ) :
    let y := (outerFastScale z n)^2
    1+2*y^(7/16:ℝ)+C*Real.log (z^4)+16*y^(1/2:ℝ) ≤ (19+4*C)*y^(1/2:ℝ) := by
  intro y
  have hz₀ := zero_lt_one.trans_le hz
  have hA := seed_scale_le_outer_scale hz n
  have hA₁ := hz.trans hA
  have hy : 1 ≤ y := one_le_pow₀ hA₁
  have hroot : y^(1/2:ℝ) = outerFastScale z n := by
    dsimp only [y]
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (zero_le_one.trans hA₁)]
  have hExp : y^(7/16:ℝ) ≤ y^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hSeed : Real.log (z^4) ≤ 4*y^(1/2:ℝ) := by
    rw [Real.log_pow,hroot]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [Real.log_le_sub_one_of_pos hz₀,hA]
  have hone : 1 ≤ y^(1/2:ℝ) := Real.one_le_rpow hy (by norm_num)
  nlinarith only [hone,hExp,mul_le_mul_of_nonneg_left hSeed hC]

/-- Exactly the powers in eq:round7-outer-uniform-payments. The multiplier
of the finite profile cost is fixed before the scale of the seed. -/
theorem outer_actual_frequency_pays_finite_costs {z L Ξ Cj D Cbase δ : ℝ} {n : ℕ}
    (hz : 1 ≤ z) (hL : 0 ≤ L) (hΞ : 0 ≤ Ξ) (hCj : 1 ≤ Cj)
    (hD : 0 ≤ D) (hBase : 0 ≤ Cbase) (hδ : 0 < δ)
    (hSeed : (D+1)*Cbase/δ ≤ Real.sqrt (Real.sqrt z))
    (hOrder : L ≤ Real.sqrt (Real.sqrt (outerFastScale z n)))
    (budget : Real.log Cj ≤ D*(L*Ξ))
    (source : Ξ ≤ Cbase*((outerFastScale z n)^2)^(1/2:ℝ)) :
    Cj ≤ (outerLayerFrequency z n)^δ ∧ Real.exp (L*Ξ) ≤ (outerLayerFrequency z n)^δ := by
  let u := outerFastScale z n
  let y := u^2
  have hA := seed_scale_le_outer_scale hz n
  have hu : 1 ≤ u := hz.trans hA
  have hu₀ := zero_lt_one.trans_le hu
  have hy : 1 ≤ y := one_le_pow₀ hu
  have hy₀ := zero_lt_one.trans_le hy
  have pow_y (p : ℝ) : y^p = u^(2*p) := by
    dsimp only [y]
    rw [← Real.rpow_natCast,← Real.rpow_mul hu₀.le]
    norm_num only [Nat.cast_ofNat] <;> rfl
  have hInv : Real.sqrt (Real.sqrt u) = y^(1/8:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hu₀.le,pow_y]
    norm_num only [show (1/2:ℝ)*(1/2) = (2:ℝ)*(1/8) by norm_num] <;> rfl
  have hOrder' : L ≤ y^(1/8:ℝ) := hOrder.trans_eq hInv
  have hδ' : (D+1)*Cbase ≤ δ*y^(1/8:ℝ) := by
    have h := hSeed.trans ((Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hA)).trans_eq hInv)
    exact (div_le_iff₀ hδ).mp h |>.trans_eq (mul_comm _ _)
  have numeric : Real.log Cj+L*Ξ ≤ δ*y^(3/4:ℝ) := calc
    _ ≤ (D+1)*(L*Ξ) := by linarith only [budget]
    _ ≤ (D+1)*(y^(1/8:ℝ)*(Cbase*y^(1/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hOrder' source hΞ (Real.rpow_nonneg hy₀.le _)) (by positivity)
    _ = ((D+1)*Cbase)*(y^(1/8:ℝ)*y^(1/2:ℝ)) := by ring
    _ ≤ (δ*y^(1/8:ℝ))*(y^(1/8:ℝ)*y^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_right hδ' (by positivity)
    _ = δ*((y^(1/8:ℝ)*y^(1/8:ℝ))*y^(1/2:ℝ)) := by ring
    _ = δ*y^(3/4:ℝ) := by
      rw [← Real.rpow_add hy₀,← Real.rpow_add hy₀]
      norm_num only [show (1/8:ℝ)+1/8+1/2 = 3/4 by norm_num]
  have hFreq : (outerLayerFrequency z n)^δ = Real.exp (δ*y^(3/4:ℝ)) := by
    rw [show outerLayerFrequency z n = Real.exp (u^(3/2:ℝ)) from rfl,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,pow_y]
    have h : (2:ℝ)*(3/4) = 3/2 := by norm_num
    rw [h,mul_comm]
  rw [hFreq]
  refine ⟨?_,Real.exp_le_exp.mpr ((le_add_of_nonneg_left (Real.log_nonneg hCj)).trans numeric)⟩
  rw [← Real.exp_log (zero_lt_one.trans_le hCj)]
  exact Real.exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hL hΞ)).trans numeric)

end ChaplyginBlowup.Seed
