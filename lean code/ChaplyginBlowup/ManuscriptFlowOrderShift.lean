import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! Fixed spatial losses in the two time formulas and in the weighted
Sobolev embedding keep a logarithmic cost linear in the same gauge. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem manuscriptFlow_scaledWeight_shift_le_orderEnvelope
    {C G H K A : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hCost : Real.log H+Real.log K+A+2 ≤ C*G) {m j s : ℕ} (hj : j ≤ m+s) :
    H*weight j A K ≤ Real.exp (((s:ℝ)+1)^16*C*G*((m:ℝ)+1)^16) := by
  have hC : 0 ≤ C*G := (by positivity [Real.log_nonneg hH,Real.log_nonneg hK] :
    0 ≤ Real.log H+Real.log K+A+2).trans hCost
  have hc : (j:ℝ) ≤ (m:ℝ)+(s:ℝ) := by exact_mod_cast hj
  have hmul : (j:ℝ)+1 ≤ ((s:ℝ)+1)*((m:ℝ)+1) := by
    nlinarith only [hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) m)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hmul 16
  rw [mul_pow] at hpow
  refine (scaledWeight_le_orderEnvelope hH hK hA j).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul hCost hpow (by positivity) hC).trans_eq (by ring)

theorem manuscriptFlow_orderEnvelope_shift_le {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G)
    {m j s : ℕ} (hj : j ≤ m+s) :
    Real.exp (C*G*((j:ℝ)+1)^16) ≤ Real.exp (((s:ℝ)+1)^16*C*G*((m:ℝ)+1)^16) := by
  have hc : (j:ℝ) ≤ (m:ℝ)+(s:ℝ) := by exact_mod_cast hj
  have hmul : (j:ℝ)+1 ≤ ((s:ℝ)+1)*((m:ℝ)+1) := by
    nlinarith only [hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) m)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hmul 16
  rw [mul_pow] at hpow
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hpow (mul_nonneg hC
    (zero_le_one.trans hG))).trans_eq (by ring))

end ChaplyginBlowup.Acoustic
