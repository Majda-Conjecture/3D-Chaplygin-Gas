import ChaplyginBlowup.PreparedPacketLevelFirstOrderCost
import ChaplyginBlowup.PreparedPacketClosedFlowTrialBudget

/-! The finite profile cost and the parent's first two flow derivatives
pay the actual lifted-flow gate on the same completed prefix. -/

noncomputable section
open Set Finset
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 8500000 in
theorem ClosedSoundProfilePrefix.liftedFlowGate_of_commonCost
    {T a R Peak U UA freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hUA : 1 ≤ UA) (hU : UA ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (l : Space →L[ℝ] ℝ) (J J₂ : ℝ≥0) :
    let k := max ((N:ℝ)+3) (16+8*(N:ℝ)+5*‖soundFibreEquiv.symm.toContinuousLinearMap‖)
    let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    T ≤ Real.exp U → ‖l‖ ≤ Real.exp U → (J:ℝ) ≤ Real.exp U → (J₂:ℝ) ≤ Real.exp U →
    11*(k*U) ≤ Real.log freq →
    ∃ W : ℝ, W = k*U ∧ 1 ≤ W ∧ T ≤ Real.exp W ∧ ‖l‖ ≤ Real.exp W ∧
      (J:ℝ) ≤ Real.exp W ∧ ((J^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W ∧
      (Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W ∧
      2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W ∧ 11*W ≤ Real.log freq := by
  intro k Bword Bflow hT hl hJ hJ₂ hGate
  let W := k*U
  have hU₁ : 1 ≤ U := hUA.trans hU
  have hU₀ : 0 ≤ U := zero_le_one.trans hU₁
  have hk₃ : 3 ≤ k := (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans (le_max_left _ _)
  have hk₁ : 1 ≤ k := (by norm_num : (1:ℝ) ≤ 3).trans hk₃
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hk₁ hU₁
  have hExp : Real.exp U ≤ Real.exp W := Real.exp_le_exp.mpr (le_mul_of_one_le_left hU₀ hk₁)
  have hJH : ((J^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W := by
    rw [NNReal.coe_mul,NNReal.coe_pow]
    calc
      _ ≤ (Real.exp U)^2*Real.exp U := mul_le_mul (pow_le_pow_left₀ J.coe_nonneg hJ 2) hJ₂
        (NNReal.coe_nonneg _) (sq_nonneg _)
      _ = Real.exp (3*U) := by rw [← pow_succ,← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk₃ hU₀)
  have hCap := P.closedLevel_firstOrderCost_le_exp hUA hU hPeak hPeakU hCost
  have hC : (Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W := by
    rw [Real.coe_toNNReal']
    exact max_le (hCap.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hU₀))) (Real.exp_nonneg _)
  have hTail : (Finset.Icc 3 N).card ≤ N := by rw [Nat.card_Icc]; omega
  have hKN : (N:ℝ)+3 ≤ W :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hk₁) hU₁)
  have hTailExp : 2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W := by
    have hCard : ((Finset.Icc 3 N).card:ℝ) ≤ (N:ℝ) := by exact_mod_cast hTail
    linarith only [Real.add_one_le_exp W,hCard,hKN]
  exact ⟨W,rfl,hW,hT.trans hExp,hl.trans hExp,hJ.trans hExp,hJH,hC,hTailExp,hGate⟩

end ChaplyginBlowup.Acoustic
