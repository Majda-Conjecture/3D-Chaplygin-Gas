import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts
import ChaplyginBlowup.SoundProfileClosedCostInduction
import ChaplyginBlowup.SoundProfileFiniteOutputWeight

/-! The common finite-profile bound pays the actual interior and exterior
radial prefactors before the new frequency is selected. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 10500000 in
theorem ClosedSoundProfilePrefix.radialCoefficientCosts_le_of_commonCost
    {T a R Peak U UA C₀ : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hPeakU : Peak ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀) (hCost : P.CommonCostBound U UA) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let L := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let Bflow := L*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
    Bflow ≤ (L*(1+8*N))*Real.exp (4*U) ∧
      C ≤ (L*N*(1+8*N))*Real.exp (4*U) ∧ H ≤ (72*C₀*N)*Real.exp ((4+(3:ℝ)^16)*U) := by
  intro Bword L Bflow C H
  have hU₀ := zero_le_one.trans hU
  let D := Real.exp U
  have hD : 1 ≤ D := Real.one_le_exp hU₀
  have hD₀ := zero_le_one.trans hD
  have hA : P.A ≤ U := by linarith only [hCost.1,hAU]
  have hr₀ := zero_le_one.trans P.radius_one_le
  have hPow (m : ℕ) : 0 ≤ weight m P.A P.r := by unfold weight; positivity
  have hWeight (m : ℕ) : D*weight m P.A P.r ≤
      Real.exp (U*(1+(m:ℝ)+(m:ℝ)^16)+2*Real.log (m.factorial:ℝ)) :=
    (mul_le_mul_of_nonneg_left (weight_le_of_parameters le_rfl (zero_le_one.trans P.radius_one_le) hCost.2.1 m) hD₀).trans
      (finiteProfileOutputWeight_fixedOrder hA m)
  have hWeight₁ : weight 1 P.A P.r ≤ Real.exp (2*U) := by
    have hExp : Real.exp (2*U) = Real.exp U*Real.exp U := by rw [two_mul,Real.exp_add]
    rw [hExp]
    simpa [weight] using mul_le_mul hCost.2.1 (Real.exp_le_exp.mpr hA) (Real.exp_nonneg _) hD₀
  have hWeight₃ : D*weight 3 P.A P.r ≤ 36*Real.exp ((4+(3:ℝ)^16)*U) := by
    refine (hWeight 3).trans_eq ?_
    have hSix : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    have hE : U*(1+(3:ℝ)+3^16) = (4+(3:ℝ)^16)*U := by ring
    simp only [hSix,Nat.cast_ofNat,hE,Real.exp_add,two_mul,Real.exp_log (by norm_num : (0:ℝ)<6)]
    ring
  have hCount : ((Finset.Icc 1 N).card:ℝ) = N := by simp [Nat.card_Icc]
  have hSub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := fun i hi =>
    Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
  have hCount₂' : ((Finset.Icc 2 N).card:ℝ) ≤ ((Finset.Icc 1 N).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  have hCount₂ : ((Finset.Icc 2 N).card:ℝ) ≤ N := hCount₂'.trans_eq hCount
  have hD₂ : D*D = Real.exp (2*U) := by rw [← Real.exp_add]; congr 1; ring
  have hDle : D ≤ Real.exp (2*U) := (le_mul_of_one_le_left hD₀ hD).trans_eq hD₂
  have hOne : 1 ≤ Real.exp (2*U) := hD.trans hDle
  have hWord : Bword ≤ (1+8*N)*Real.exp (2*U) := by
    have hTerm (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (j : ℕ) :
        P.meanCap i j+Peak*P.oscillationCap i j ≤ 2*Real.exp (2*U) := by
      obtain ⟨hm,ho⟩ := hCost.2.2 i (Finset.mem_Icc.mp hi).2 j
      rw [two_mul]
      exact add_le_add (hm.trans hDle) ((mul_le_mul hPeakU ho (P.caps_nonneg i j).2 hD₀).trans_eq hD₂)
    calc
      _ ≤ Real.exp (2*U)+∑ _i ∈ Finset.Icc 1 N, ∑ _j ∈ range 4, 2*Real.exp (2*U) :=
        add_le_add hOne (sum_le_sum fun i hi => sum_le_sum fun j _ => hTerm i hi j)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,hCount,Nat.cast_ofNat]; ring
  have hMean : ∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1) ≤ 2*N*D := by
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 2 N, (D+D) := sum_le_sum fun i hi =>
        add_le_add (hCost.2.2 i (Finset.mem_Icc.mp hi).2 0).1 (hCost.2.2 i (Finset.mem_Icc.mp hi).2 1).1
      _ ≤ N*(D+D) := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCount₂ (add_nonneg hD₀ hD₀)
      _ = _ := by ring
  have hB₀ : 0 ≤ (1+8*(N:ℝ))*Real.exp (2*U) := by positivity
  have hFlow : Bflow ≤ L*((1+8*N)*Real.exp (2*U))*Real.exp (2*U) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hWord (norm_nonneg _)) hWeight₁ (hPow 1) (mul_nonneg (norm_nonneg _) hB₀)
  have hExp : Real.exp (4*U) = Real.exp (2*U)*Real.exp (2*U) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hFlow.trans_eq (by rw [hExp]; ring),?_,?_⟩
  ·
    calc
      C ≤ N*(L*((1+8*N)*Real.exp (2*U))*Real.exp (2*U)) :=
        (mul_le_mul_of_nonneg_left hFlow (Nat.cast_nonneg ((Finset.Icc 2 N).card))).trans
          (mul_le_mul_of_nonneg_right hCount₂ (by positivity))
      _ = _ := by rw [hExp]; ring
  · calc
      H ≤ C₀*(2*N*D)*weight 3 P.A P.r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMean hC₀) (hPow 3)
      _ = (2*C₀*N)*(D*weight 3 P.A P.r) := by ring
      _ ≤ (2*C₀*N)*(36*Real.exp ((4+(3:ℝ)^16)*U)) := mul_le_mul_of_nonneg_left hWeight₃ (by positivity)
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
