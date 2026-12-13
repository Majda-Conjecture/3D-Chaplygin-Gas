import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! In the slow product with an oscillatory left factor, the measured
weight stays on that factor. The single derivative stays on the actual
right factor and is estimated pointwise. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9200000 in
theorem closedProfileSpatialProduct_measuredLeft_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (U V : SoundProfile) (t : Icc (0:ℝ) T) (m k oU oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (H C : ℕ → ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ j ≤ k, 0 ≤ H j) → (∀ j ≤ k, 0 ≤ C j) →
    (∀ j ≤ k, ∀ l ≤ m, let J := profileSlabTimeWordJet d q (profileSoundFibre U) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+oU) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre V) j t) x l‖ ≤ C j*weight (l+j+oV) a r) →
    let W := profileSoundFibre (closedProfileSpatialProduct T U V)
    let J := profileSlabTimeWordJet d q W k t m
    ContDiffOn ℝ ∞ W S ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (18*∑ j ∈ range (k+1), C j*H (k-j))*weight (m+k+oU+oV+1) a r := by
  intro Ω S d hU hV hH hC hUJet hVJet W J
  let U' := profileSoundFibre U
  let V' := profileSoundFibre V
  have hU' := profileSoundFibre_contDiffOn hU
  have hV' := profileSoundFibre_contDiffOn hV
  let Dv (i : Fin 3) (z : ℝ × (Space × ℝ)) := directional (d i.castSucc) (fun x => V' (z.1,x)) z.2
  have hd (i : Fin 3) : d i.castSucc = (axis i,0) := by simp [d,transverseLabelAngleAxis]
  have hDv (i : Fin 3) : ContDiffOn ℝ ∞ (Dv i) S :=
    (profileSlabTimeSlice_directional hT (d i.castSucc) hV' k t).1
  let B (i : Fin 3) := (-(soundPrincipal (axis i))).flip
  let f (i : Fin 3) (z : ℝ × (Space × ℝ)) := B i (Dv i z) (U' z)
  have hf (i : Fin 3) : ContDiffOn ℝ ∞ (f i) S := ((B i).contDiff.comp_contDiffOn (hDv i)).clm_apply hU'
  have hRead : EqOn W (fun z => ∑ i : Fin 3, f i z) S := by
    intro z hz
    have h := profileSoundFibre_closedSpatialProduct_eq (T := T) U V (hV.differentiableOn (by simp)) hz
    simp only [f,B,flip_apply,Dv,hd,neg_apply,sum_neg_distrib]
    exact h
  have hReg : ContDiffOn ℝ ∞ W S := (ContDiffOn.sum (s := univ) (f := f) (fun i _ => hf i)).congr hRead
  have hSlice : profileSlabTimeSlice T W k t = profileSlabTimeSlice T (fun z => ∑ i : Fin 3, f i z) k t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,x) ∈ S from ⟨hs,mem_univ _⟩)) t.property
  let wgt := weight (m+k+oU+oV+1) a r
  let Jf (i : Fin 3) := profileSlabTimeWordJet d q (f i) k t m
  have hDjet (i : Fin 3) (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T (Dv i) j t) x l‖ ≤ C j*weight (l+j+(oV+1)) a r := by
    rw [(profileSlabTimeSlice_directional hT (d i.castSucc) hV' j t).2]
    exact (norm_orderedWordJet_directional_le d (profileSlabTimeSlice T V' j t) x l i.castSucc).trans
      (by simpa only [show l+1+j+oV = l+j+(oV+1) by omega] using hVJet j hj (l+1) (Nat.succ_le_succ hl) x)
  have hTerm (i : Fin 3) : MemLp (Jf i) p ν ∧ lpNorm (Jf i) p ν ≤
      (6*∑ j ∈ range (k+1), C j*H (k-j))*wgt := by
    have hB : ‖B i‖ ≤ 2 := by
      dsimp only [B]
      rw [opNorm_flip,opNorm_neg]
      simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using soundPrincipal_norm_le (axis i)
    obtain ⟨hMem,hCap⟩ := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight hT hp
      d (B i) (Dv i) U' t m k (oV+1) oU q ha hr C H (hDv i) hU' hC hH (hDjet i) hUJet
    refine ⟨hMem,hCap.trans ?_⟩
    rw [show m+k+(oV+1)+oU = m+k+oU+oV+1 by omega,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_right _ (by dsimp only [wgt,weight]; positivity)
    apply sum_le_sum
    intro j hj
    have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB (hC j hjk)) (show (0:ℝ) ≤ 3 by norm_num)) (hH (k-j) (Nat.sub_le k j))
    exact h.trans_eq (by ring)
  have hJ : J = ∑ i : Fin 3, Jf i := by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T W k t) x m) = _
    rw [hSlice]
    exact profileSlabTimeWordJet_fun_sum hT univ d q f (fun i _ => hf i) k t m
  refine ⟨hReg,?_⟩
  rw [hJ]
  have hMem (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) := (hTerm i).1
  refine ⟨memLp_finsetSum' _ hMem, (lpNorm_sum_le hMem hp).trans ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (6*∑ j ∈ range (k+1), C j*H (k-j))*wgt := sum_le_sum fun i _ => (hTerm i).2
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,wgt]; ring

end ChaplyginBlowup.Acoustic
