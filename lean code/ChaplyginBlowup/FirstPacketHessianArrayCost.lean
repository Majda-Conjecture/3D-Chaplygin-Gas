import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! Fixed coefficients of the closed first-wave Hessian are read directly
from the measured finite profile. Their cost is fixed before frequency
selection, including the two derivatives of the actual second sound. -/

noncomputable section

open Set Finset ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem sum_le_exp_of_uniform {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {C z : ℝ} (hz : 1 ≤ z) (ha : ∀ i ∈ s, a i ≤ Real.exp (C * z)) :
    (∑ i ∈ s, a i) ≤ Real.exp ((C + Real.log (max (1 : ℝ) (s.card : ℝ))) * z) := by
  by_cases h0 : s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.mp h0
    rw [hs]
    rw [Finset.sum_empty]
    exact (Real.exp_pos _).le
  · have hpos : 0 < s.card := Nat.pos_of_ne_zero h0
    have hcard_one_nat : 1 ≤ s.card := Nat.succ_le_of_lt hpos
    have hcard_one : (1 : ℝ) ≤ (s.card : ℝ) := by
      rw [← Nat.cast_one]
      exact Nat.cast_le.mpr hcard_one_nat
    have hcardpos : (0 : ℝ) < (s.card : ℝ) := by linarith
    have hlog_card_nonneg : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg hcard_one
    have hlog_le : Real.log (s.card : ℝ) ≤ Real.log (max (1 : ℝ) (s.card : ℝ)) :=
      Real.log_le_log hcardpos (le_max_right _ _)
    have hlog_max_nonneg : 0 ≤ Real.log (max (1 : ℝ) (s.card : ℝ)) :=
      le_trans hlog_card_nonneg hlog_le
    have hlog_max_le : Real.log (max (1 : ℝ) (s.card : ℝ)) ≤
        Real.log (max (1 : ℝ) (s.card : ℝ)) * z := by
      calc
        Real.log (max (1 : ℝ) (s.card : ℝ)) =
            Real.log (max (1 : ℝ) (s.card : ℝ)) * 1 := by ring
        _ ≤ Real.log (max (1 : ℝ) (s.card : ℝ)) * z :=
          mul_le_mul_of_nonneg_left hz hlog_max_nonneg
    have hcard_le : (s.card : ℝ) ≤
        Real.exp (Real.log (max (1 : ℝ) (s.card : ℝ)) * z) := by
      calc
        (s.card : ℝ) = Real.exp (Real.log (s.card : ℝ)) :=
          (Real.exp_log hcardpos).symm
        _ ≤ Real.exp (Real.log (max (1 : ℝ) (s.card : ℝ))) :=
          Real.exp_le_exp.mpr hlog_le
        _ ≤ Real.exp (Real.log (max (1 : ℝ) (s.card : ℝ)) * z) :=
          Real.exp_le_exp.mpr hlog_max_le
    calc
      (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.exp (C * z) := Finset.sum_le_sum ha
      _ = (s.card : ℝ) * Real.exp (C * z) := by simp
      _ ≤ Real.exp (Real.log (max (1 : ℝ) (s.card : ℝ)) * z) *
          Real.exp (C * z) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = Real.exp ((C + Real.log (max (1 : ℝ) (s.card : ℝ))) * z) := by
        rw [← Real.exp_add]
        congr 1
        ring

private theorem mul_le_exp_of_nonneg {a b C D z : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ Real.exp (C * z)) (hB : b ≤ Real.exp (D * z)) :
    a * b ≤ Real.exp ((C + D) * z) := by
  have hCexp_nonneg : 0 ≤ Real.exp (C * z) := (Real.exp_pos _).le
  calc
    a * b ≤ Real.exp (C * z) * b := mul_le_mul_of_nonneg_right hA hb
    _ ≤ Real.exp (C * z) * Real.exp (D * z) :=
      mul_le_mul_of_nonneg_left hB hCexp_nonneg
    _ = Real.exp ((C + D) * z) := by
      rw [← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 9800000 in
theorem firstPacket_hessian_caps_of_measured_arrays
    {N : ℕ} {L A r Peak U : ℝ} (meanCap oscillationCap : ℕ → ℕ → ℝ)
    (hN : 2 ≤ N) (hU : 1 ≤ U) (hL₀ : 0 ≤ L) (hA : 0 ≤ A) (hAU : A ≤ U)
    (hr : 1 ≤ r) (hrU : r ≤ Real.exp U) (hPk : 0 ≤ Peak) (hPeak : Peak ≤ Real.exp U)
    (hNonneg : ∀ i j, 0 ≤ meanCap i j ∧ 0 ≤ oscillationCap i j)
    (hCaps : ∀ i ≤ N, ∀ j, meanCap i j ≤ Real.exp U ∧ oscillationCap i j ≤ Real.exp U) :
    let W := L*(16*weight 2 A r)
    let M := W*meanCap 2 0
    let C := W*(1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, (meanCap i j+Peak*oscillationCap i j))
    let J := ((Finset.Icc 3 N).card:ℝ)
    let Bc := L*(256*((meanCap 2 0+Peak*oscillationCap 2 0)*weight 4 A r))
    let Kword := 2+Real.log (2:ℝ)+Real.log (4:ℝ)+Real.log (max 1 (N:ℝ))+Real.log (2:ℝ)
    let Kweight := 5+(4:ℝ)^16+2*Real.log (24:ℝ)
    let D := Kword+Kweight+Real.log (256:ℝ)+Real.log (max 1 L)
    1 ≤ D ∧ Bc ∈ Icc 0 (Real.exp (D*U)) ∧ M ∈ Icc 0 (Real.exp (D*U)) ∧
      C ∈ Icc 0 (Real.exp (D*U)) ∧ J ∈ Icc 0 (Real.exp (D*U)) := by
  intro W M C J Bc Kword Kweight D
  have hU₀ := zero_le_one.trans hU
  let E := Real.exp U
  have hE : 1 ≤ E := Real.one_le_exp hU₀
  have hE₀ := zero_le_one.trans hE
  let wt (i j : ℕ) := meanCap i j+Peak*oscillationCap i j
  let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, wt i j
  have hwt (i j : ℕ) : 0 ≤ wt i j :=
    add_nonneg (hNonneg i j).1 (mul_nonneg hPk (hNonneg i j).2)
  have eMono {a b : ℝ} (h : a ≤ b) : Real.exp (a*U) ≤ Real.exp (b*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hU₀)
  have payConst {a : ℝ} (ha : 1 ≤ a) : a ≤ Real.exp (Real.log a*U) :=
    (Real.exp_log (zero_lt_one.trans_le ha)).symm.le.trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg ha) hU))
  have log2 := Real.log_nonneg one_le_two
  have log4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have log24 := Real.log_nonneg (show (1:ℝ) ≤ 24 by norm_num)
  have log256 := Real.log_nonneg (show (1:ℝ) ≤ 256 by norm_num)
  have logN := Real.log_nonneg (le_max_left (1:ℝ) (N:ℝ))
  have logL := Real.log_nonneg (le_max_left (1:ℝ) L)
  let Kterm := 2+Real.log (2:ℝ)
  let Ksum := Kterm+Real.log (4:ℝ)+Real.log (max 1 (N:ℝ))
  have hKsum : 0 ≤ Ksum := by dsimp only [Ksum,Kterm]; linarith only [log2,log4,logN]
  have hD : 1 ≤ D := by
    dsimp only [D,Kword,Kweight]
    linarith only [log2,log4,log24,log256,logN,logL,pow_nonneg (by norm_num : (0:ℝ) ≤ 4) 16]
  have hterm (i : ℕ) (hi : i ≤ N) (j : ℕ) : wt i j ≤ Real.exp (Kterm*U) := by
    obtain ⟨hm,ho⟩ := hCaps i hi j
    have hEE : E ≤ E*E := le_mul_of_one_le_left hE₀ hE
    have hWt : wt i j ≤ 2*(E*E) := (add_le_add (hm.trans hEE)
      (mul_le_mul hPeak ho (hNonneg i j).2 hE₀)).trans_eq (by ring)
    have hSquare : E*E = Real.exp (2*U) := by dsimp only [E]; rw [← Real.exp_add,two_mul]
    rw [hSquare] at hWt
    have prod := mul_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.exp_nonneg (2*U))
      (payConst (show (1:ℝ) ≤ 2 by norm_num)) (le_refl (Real.exp (2*U)))
    exact hWt.trans (by simpa only [Kterm,add_comm 2 (Real.log 2)] using prod)
  have hsums : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, wt i j) ≤ Real.exp (Ksum*U) := by
    have h := sum_le_exp_of_uniform (Finset.Icc 1 N) (fun i => ∑ j ∈ range 4, wt i j)
      (C := Kterm+Real.log (4:ℝ)) hU (fun i hi => by
        have t := sum_le_exp_of_uniform (range 4) (wt i) hU
          (fun j _ => hterm i (Finset.mem_Icc.mp hi).2 j)
        simpa [max_eq_right (show (1:ℝ) ≤ 4 by norm_num)] using t)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel,Ksum] using h
  have hWord : Bword ≤ Real.exp (Kword*U) := by
    have hExp : 1 ≤ Real.exp (Ksum*U) := Real.one_le_exp (mul_nonneg hKsum hU₀)
    have hB : Bword ≤ 2*Real.exp (Ksum*U) := by
      exact (add_le_add hExp hsums).trans_eq (by ring)
    have prod := mul_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.exp_nonneg (Ksum*U))
      (payConst (show (1:ℝ) ≤ 2 by norm_num)) (le_refl (Real.exp (Ksum*U)))
    exact hB.trans (prod.trans_eq (congrArg Real.exp (by dsimp only [Kword,Ksum,Kterm]; ring)))
  have hR : 0 ≤ r := zero_le_one.trans hr
  have hW₀ (m : ℕ) : 0 ≤ weight m A r := by unfold weight; positivity
  have hWeight : weight 4 A r ≤ Real.exp (Kweight*U) := by
    have hCoef : (24:ℝ)^2 = Real.exp (2*Real.log 24) := by
      rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 24),pow_two]
    have hp : r^4 ≤ Real.exp (4*U) :=
      (pow_le_pow_left₀ hR hrU 4).trans_eq (by rw [← Real.exp_nat_mul] <;> rfl)
    have ha : Real.exp (A*(4:ℝ)^16) ≤ Real.exp ((4:ℝ)^16*U) :=
      Real.exp_le_exp.mpr (by
        exact (mul_le_mul_of_nonneg_right hAU (by positivity : (0:ℝ) ≤ 4^16)).trans_eq (mul_comm _ _))
    calc
      weight 4 A r = r^4*(24:ℝ)^2*Real.exp (A*(4:ℝ)^16) := by
        simp only [weight,show (Nat.factorial 4 : ℕ) = 24 by decide,Nat.cast_ofNat]
      _ ≤ (Real.exp (4*U)*Real.exp (2*Real.log 24))*Real.exp ((4:ℝ)^16*U) :=
        mul_le_mul ((mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (congrArg (Real.exp (4*U)*·) hCoef)) ha
          (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (4*U+2*Real.log 24+(4:ℝ)^16*U) := by rw [← Real.exp_add,← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        dsimp only [Kweight]
        nlinarith only [mul_le_mul_of_nonneg_left hU log24,hU])
  have hWeight₂ := (weight_mono_order hA hr (by decide : 2 ≤ 4)).trans hWeight
  have hL := (le_max_right (1:ℝ) L).trans (payConst (le_max_left (1:ℝ) L))
  have Wcost : W ≤ Real.exp ((Real.log (max 1 L)+Real.log 16+Kweight)*U) := by
    have h16 := payConst (show (1:ℝ) ≤ 16 by norm_num)
    have h16w := mul_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 16) (hW₀ 2) h16 hWeight₂
    have h := mul_le_exp_of_nonneg hL₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (hW₀ 2)) hL h16w
    exact h.trans_eq (congrArg Real.exp (by ring))
  have W₀ : 0 ≤ W :=
    mul_nonneg hL₀ (mul_nonneg (by norm_num) (hW₀ 2))
  have bCost : Bc ≤ Real.exp (D*U) := by
    have b := mul_le_exp_of_nonneg (hwt 2 0) (hW₀ 4) (hterm 2 hN 0) hWeight
    have a := mul_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 256) (mul_nonneg (hwt 2 0) (hW₀ 4))
      (payConst (show (1:ℝ) ≤ 256 by norm_num)) b
    apply (mul_le_exp_of_nonneg hL₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
      (mul_nonneg (hwt 2 0) (hW₀ 4))) hL a).trans
    apply eMono
    dsimp only [D,Kword,Kterm]
    linarith only [log2,log4,logN]
  have h16 := Real.log_le_log (by norm_num : (0:ℝ) < 16) (by norm_num : (16:ℝ) ≤ 256)
  have mCost : M ≤ Real.exp (D*U) := by
    have hm : meanCap 2 0 ≤ Real.exp (1*U) := by
      rw [one_mul]
      exact (hCaps 2 hN 0).1
    apply (mul_le_exp_of_nonneg W₀ (hNonneg 2 0).1 Wcost hm).trans
    apply eMono
    dsimp only [D,Kword]
    linarith only [h16,log2,log4,logN]
  have Bword₀ : 0 ≤ Bword := add_nonneg zero_le_one (sum_nonneg fun i _ => sum_nonneg fun j _ => hwt i j)
  have cCost : C ≤ Real.exp (D*U) :=
    (mul_le_exp_of_nonneg W₀ Bword₀ Wcost hWord).trans (eMono (by dsimp only [D]; linarith only [h16]))
  have cardLe : J ≤ (N:ℝ) := by
    dsimp only [J]
    exact_mod_cast (show (Finset.Icc 3 N).card ≤ N by simp only [Nat.card_Icc]; omega)
  have jCost : J ≤ Real.exp (D*U) := by
    refine (cardLe.trans ((le_max_right _ _).trans (payConst (le_max_left (1:ℝ) (N:ℝ))))).trans
      (eMono ?_)
    dsimp only [D,Kword,Kweight]
    linarith only [log2,log4,log24,log256,logL,pow_nonneg (by norm_num : (0:ℝ) ≤ 4) 16]
  exact ⟨hD,⟨mul_nonneg hL₀ (mul_nonneg (by norm_num) (mul_nonneg (hwt 2 0) (hW₀ 4))),bCost⟩,
    ⟨mul_nonneg W₀ (hNonneg 2 0).1,mCost⟩,⟨mul_nonneg W₀ Bword₀,cCost⟩,⟨Nat.cast_nonneg _,jCost⟩⟩

end ChaplyginBlowup.Acoustic
