import ChaplyginBlowup.SoundProfileAcousticSourceExponentialCost
import ChaplyginBlowup.SoundProfileShiftSumExponentialCost

/-! Account for the actual transverse source before the history and
forward propagators. The angular term with the incoming profile remains. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
theorem transverseProjectedSourceCosts_le_exp {n q : ℕ} {U : ℝ} (hU : 1 ≤ U)
    {Hv Hb Hc Hi : ℕ → ℝ} {CV Hm Hu : ℕ → ℕ → ℝ}
    (hn : 1 ≤ n)
    (hCoeff : ∀ j ≤ q, (0 ≤ Hv j ∧ Hv j ≤ Real.exp U) ∧ (0 ≤ Hb j ∧ Hb j ≤ Real.exp U) ∧
      (0 ≤ Hc j ∧ Hc j ≤ Real.exp U) ∧ (0 ≤ Hi j ∧ Hi j ≤ Real.exp U))
    (hSlots : ∀ i ∈ Icc 1 n, ∀ j ≤ q,
      (0 ≤ CV i j ∧ CV i j ≤ Real.exp U) ∧ (0 ≤ Hm i j ∧ Hm i j ≤ Real.exp U) ∧
        (0 ≤ Hu i j ∧ Hu i j ≤ Real.exp U)) :
    let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
    let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
    let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
    let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
    let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
    let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
      18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
    let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
    let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
    let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
    ∀ k ≤ q, Sskew k ≤ Real.exp ((30+4*((q:ℝ)+1))*U) ∧ Sp k ≤ Real.exp ((6+((q:ℝ)+1))*U) ∧
      So k ≤ Real.exp ((255+2*(n:ℝ)+3*((q:ℝ)+1))*U) := by
  intro Hd He Ks Sskew Sp slow phase angular So k hk
  let E := Real.exp U
  let Q := (q:ℝ)+1
  have hn' : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn,le_rfl⟩
  have h1 : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,hn⟩
  have hU₀ := zero_le_one.trans hU
  have hE₀ : 0 ≤ E := Real.exp_nonneg _
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hQ₀ := zero_le_one.trans hQ
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    rw [Real.exp_add]
    calc
      _ ≤ Real.exp a*2 := (add_le_add hx hy).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _)
  have hExp (z : ℝ) (hz : 0 ≤ z) : z ≤ Real.exp (z*U) :=
    (le_mul_of_one_le_right hz hU).trans (by linarith only [Real.add_one_le_exp (z*U)])
  have hsum {F G : ℕ → ℝ} {a b : ℝ} (l : ℕ) (hl : l ≤ q)
      (hF : ∀ i ≤ l, F i ≤ Real.exp a) (hG : ∀ i ≤ l, 0 ≤ G i ∧ G i ≤ Real.exp b) :
      (∑ j ∈ range (l+1), F j*G (l-j)) ≤ Real.exp (a+b+Q*U) := by
    refine (sum_range_le_exp_of_le_exp (l+1) (B := a+b) (fun j hj => ?_)).trans
      (Real.exp_le_exp.mpr ?_)
    · have hgj := hG (l-j) (Nat.sub_le _ _)
      exact hmul hgj.1 (hF j (Nat.le_of_lt_succ hj)) hgj.2
    · have hJ : (l:ℝ) ≤ (q:ℝ) := by exact_mod_cast hl
      have hQ' := le_mul_of_one_le_right hQ₀ hU
      push_cast
      dsimp only [Q] at hQ' ⊢
      linarith only [hJ,hQ']
  have hCommon (z : ℝ) (hz : 0 ≤ z) {F G : ℕ → ℝ} {a b : ℝ} (l : ℕ) (hl : l ≤ q)
      (hF : ∀ i ≤ l, F i ≤ Real.exp a) (hG : ∀ i ≤ l, 0 ≤ G i ∧ G i ≤ Real.exp b) :
      (∑ j ∈ range (l+1), z*(F j*G (l-j))) ≤ Real.exp (z*U+(a+b+Q*U)) := by
    rw [← mul_sum,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (hsum l hl hF hG) hz).trans
      (mul_le_mul_of_nonneg_right (hExp z hz) (Real.exp_nonneg _))
  have hHd (j : ℕ) (hj : j ≤ q) : Hd j ≤ Real.exp ((5+Q)*U) :=
    (hCommon 3 (by norm_num) j hj (a := U) (b := U) (F := Hi) (G := Hb)
      (fun i hi => (hCoeff i (hi.trans hj)).2.2.2.2)
      (fun i hi => (hCoeff i (hi.trans hj)).2.1)).trans_eq (congrArg Real.exp (by ring))
  have hHe (j : ℕ) (hj : j ≤ q) : 0 ≤ He j ∧ He j ≤ Real.exp ((9+2*Q)*U) := by
    constructor
    · apply sum_nonneg
      intro i hi
      have hi' := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hj
      have hHd₀ : 0 ≤ Hd i := sum_nonneg fun l hl => mul_nonneg (by norm_num)
        (mul_nonneg (hCoeff l ((Nat.le_of_lt_succ (mem_range.mp hl)).trans hi')).2.2.2.1
          (hCoeff (i-l) ((Nat.sub_le _ _).trans hi')).2.1.1)
      exact mul_nonneg (mul_nonneg (by norm_num) hHd₀) (hSlots n hn' (j-i) ((Nat.sub_le _ _).trans hj)).2.2.1
    · calc
        _ = ∑ i ∈ range (j+1), 3*(Hd i*Hu n (j-i)) := sum_congr rfl (fun _ _ => by ring)
        _ ≤ _ := (hCommon 3 (by norm_num) j hj (F := Hd) (G := Hu n) (a := (5+Q)*U) (b := U)
          (fun i hi => hHd i (hi.trans hj)) (fun i hi => (hSlots n hn' i (hi.trans hj)).2.2)).trans_eq
            (congrArg Real.exp (by ring))
  have hKs (j : ℕ) (hj : j ≤ q) : Ks j ≤ Real.exp ((8+Q)*U) := by
    calc
      _ = ∑ i ∈ range (j+1), 6*(Hv i*Hb (j-i)) := sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := (hCommon 6 (by norm_num) j hj (F := Hv) (G := Hb) (a := U) (b := U)
        (fun i hi => (hCoeff i (hi.trans hj)).1.2) (fun i hi => (hCoeff i (hi.trans hj)).2.1)).trans_eq
          (congrArg Real.exp (by ring))
  refine ⟨?_,?_,?_⟩
  · calc
      _ = ∑ j ∈ range (k+1), 3*(Ks j*He (k-j)) := sum_congr rfl (fun _ _ => by ring)
      _ ≤ Real.exp ((20+4*Q)*U) := (hCommon 3 (by norm_num) k hk (F := Ks) (G := He)
        (fun i hi => hKs i (hi.trans hk)) (fun i hi => hHe i (hi.trans hk))).trans_eq (congrArg Real.exp (by ring))
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hU₀)
  · calc
      _ = ∑ j ∈ range (k+1), 3*(Hc j*Hu n (k-j)) := sum_congr rfl (fun _ _ => by ring)
      _ ≤ Real.exp ((5+Q)*U) := (hCommon 3 (by norm_num) k hk (F := Hc) (G := Hu n)
        (a := U) (b := U) (fun i hi => (hCoeff i (hi.trans hk)).2.2.1.2)
        (fun i hi => (hSlots n hn' i (hi.trans hk)).2.2)).trans_eq (congrArg Real.exp (by ring))
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hU₀)
  · let L := (240+2*(n:ℝ)+3*Q)*U
    have hL := closedAcousticInputUniformWordCap_le_exp (n := n) (q := q) hU (Cz := 0) (Hκ := 0)
      (Hp := 0) (B := Hb) (C := CV) (D := Hm) (H := Hu)
      (fun j hj => ⟨⟨le_rfl,hE₀⟩,(hCoeff j hj).2.1,⟨le_rfl,hE₀⟩⟩)
      (fun _ _ => ⟨le_rfl,hE₀⟩)
      (fun i hi => hSlots i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.sub_le _ _)⟩))
    have hEarlier : (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij)+
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) ≤ Real.exp L := by
      let D := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij)+
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2)
      have hsingle := single_le_sum (f := fun j => max 0 (acousticInputStageWordCost n j 0 Hb CV Hm Hu 0 0))
        (fun _ _ => le_max_left _ _) (mem_range.mpr (Nat.lt_succ_of_le hk))
      change max 0 (acousticInputStageWordCost n k 0 Hb CV Hm Hu 0 0) ≤
        closedAcousticInputUniformWordCap n q 0 Hb CV Hm Hu 0 0 at hsingle
      have heq : acousticInputStageWordCost n k 0 Hb CV Hm Hu 0 0 = 2*D := by
        simp only [acousticInputStageWordCost,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,add_zero,zero_add,
          centeredEarlierProfileCost,D,slow,angular,phase,mul_assoc]
      rw [heq] at hsingle
      exact (show D ≤ max 0 (2*D) by linarith only [le_max_left (0:ℝ) (2*D),le_max_right (0:ℝ) (2*D)]).trans
        (hsingle.trans hL)
    have hPhase (j : ℕ) (hj : j ≤ k) : phase 1 n j ≤ Real.exp ((5+Q)*U) := by
      simp only [phase,one_mul]
      calc
        _ = ∑ i ∈ range (j+1), 3*(Hb i*CV n (j-i)) := sum_congr rfl (fun _ _ => by ring)
        _ ≤ _ := (hCommon 3 (by norm_num) j (hj.trans hk) (F := Hb) (G := CV n) (a := U) (b := U)
          (fun i hi => (hCoeff i (hi.trans (hj.trans hk))).2.1.2)
          (fun i hi => (hSlots n hn' i (hi.trans (hj.trans hk))).1)).trans_eq (congrArg Real.exp (by ring))
    have hIncoming : angular k 1 n 1 ≤ Real.exp ((9+2*Q)*U) := by
      calc
        _ = ∑ j ∈ range (k+1), 3*(phase 1 n j*Hu 1 (k-j)) := sum_congr rfl (fun _ _ => by ring)
        _ ≤ _ := (hCommon 3 (by norm_num) k hk (F := phase 1 n) (G := Hu 1) (a := (5+Q)*U) (b := U)
          hPhase (fun i hi => (hSlots 1 h1 i (hi.trans hk)).2.2)).trans_eq (congrArg Real.exp (by ring))
    have hPay : (9+2*Q)*U ≤ L := mul_le_mul_of_nonneg_right
      (by linarith only [hQ₀,Nat.cast_nonneg (α := ℝ) n]) hU₀
    exact (hadd hEarlier (hIncoming.trans (Real.exp_le_exp.mpr hPay))).trans
      (Real.exp_le_exp.mpr (show L+U ≤ (255+2*(n:ℝ)+3*Q)*U by dsimp only [L]; linarith only [hU₀]))

end ChaplyginBlowup.Acoustic
