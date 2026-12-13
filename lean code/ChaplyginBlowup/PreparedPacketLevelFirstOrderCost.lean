import ChaplyginBlowup.SoundProfileClosedLevelFirstOrder
import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! The first-order cylinder constant for the lifted flow is computed
from the actual completed profile levels before the frequency is chosen. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.closedLevel_firstOrderCost_le_exp
    {T a R Peak U UA : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hUA : 1 ≤ UA) (hU : UA ≤ U) (hPeak : 0 ≤ Peak) (hPeak' : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    5*Bflow ≤ Real.exp ((16+8*(N:ℝ)+5*‖soundFibreEquiv.symm.toContinuousLinearMap‖)*U) := by
  intro Bword Bflow
  let Y := Real.exp U
  let B := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have hU₁ : 1 ≤ U := hUA.trans hU
  have hY : 1 ≤ Y := Real.one_le_exp (zero_le_one.trans hU₁)
  have hY₀ := zero_le_one.trans hY
  have hY₂ : 1 ≤ Y^2 := one_le_pow₀ hY
  have hCap (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (j : ℕ) :
      P.meanCap i j+Peak*P.oscillationCap i j ≤ 2*Y^2 := by
    obtain ⟨hc,hk⟩ := hCost.2.2 i (Finset.mem_Icc.mp hi).2 j
    have hM := (P.caps_nonneg i j).2
    have hOne := le_self_pow₀ hY (by decide : (2:ℕ) ≠ 0)
    refine (add_le_add (hc.trans hOne) (mul_le_mul hPeak' hk hM hY₀)).trans_eq ?_
    change Y^2+Y*Y = 2*Y^2
    ring
  have hSum : Bword ≤ (1+8*(N:ℝ))*Y^2 := by
    have hTerm : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)) ≤
        ∑ _i ∈ Finset.Icc 1 N, ∑ _j ∈ Finset.range 4, 2*Y^2 :=
      sum_le_sum fun i hi => sum_le_sum fun j _ => hCap i hi j
    have hCard : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    simp only [sum_const,card_range,hCard,nsmul_eq_mul,Nat.cast_ofNat] at hTerm
    dsimp only [Bword]
    nlinarith only [hTerm,hY₂]
  have hWeight : weight 1 P.A P.r ≤ Y^2 := by
    have hAx : P.A ≤ U := (show P.A ≤ UA by linarith only [hCost.1]).trans hU
    have h := mul_le_mul hCost.2.1 (Real.exp_le_exp.mpr hAx) (Real.exp_nonneg _ : (0:ℝ) ≤ Real.exp P.A) hY₀
    simpa only [weight,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one,pow_two] using h
  have hB : 0 ≤ B := norm_nonneg _
  have hEx (M : ℝ) (hM : 0 ≤ M) : M ≤ Real.exp (M*U) := by
    have h := le_mul_of_one_le_right hM hU₁
    linarith only [h,Real.add_one_le_exp (M*U)]
  have hY₄ : Y^4 = Real.exp (4*U) := by
    symm
    exact_mod_cast Real.exp_nat_mul U 4
  have hPweight : 0 ≤ weight 1 P.A P.r := by
    unfold weight
    positivity [P.radius_one_le]
  calc
    _ ≤ (5*B)*(1+8*(N:ℝ))*Y^4 := by
      have h := mul_le_mul hSum hWeight hPweight (show 0 ≤ (1+8*(N:ℝ))*Y^2 by positivity)
      have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 5*B by positivity)
      dsimp only [Bflow]
      exact (le_of_eq (by dsimp only [B]; ring)).trans (ht.trans_eq (by ring))
    _ ≤ Real.exp ((5*B)*U)*Real.exp ((1+8*(N:ℝ))*U)*Y^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hEx _ (by positivity)) (hEx _ (by positivity))
        (by positivity) (Real.exp_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [hY₄,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [B]
      nlinarith only [hU₁]

end ChaplyginBlowup.Acoustic
