import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.SoundProfileKnownSource
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.TransversePhysicalForcingMemLp

/-! The actual slow product in the finite profile source, read on the
physical space-angle cylinder at every closed time. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- The manuscript fibre of a physical profile, with time separated
from the space-angle variables. -/
def profileSoundFibre (V : SoundProfile) (z : ℝ × (Space × ℝ)) : AcousticFibre :=
  soundFibreEquiv (V ((z.1,z.2.1),z.2.2))

theorem profileSoundFibre_contDiffOn {T : ℝ} {V : SoundProfile}
    (hV : ContDiffOn ℝ ∞ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (profileSoundFibre V) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) := by
  let xyz (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have h : ContDiff ℝ ∞ xyz :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  exact soundFibreEquiv.contDiff.comp_contDiffOn
    (hV.comp h.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩))

/-- The closed slow bilinear term of `meanProfileIntegrandWithin`. -/
def closedProfileSpatialProduct (T : ℝ) (U V : SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  soundSpaceOperator (U w)
    ((fderivWithin ℝ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) w).comp
      (inl ℝ SpaceTime ℝ))

set_option maxHeartbeats 3800000 in
theorem profileSoundFibre_closedSpatialProduct_eq {T : ℝ} (U V : SoundProfile)
    (hV : DifferentiableOn ℝ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let Dv (i : Fin 3) (z : ℝ × (Space × ℝ)) :=
      directional ((axis i,0) : Space × ℝ) (fun x => profileSoundFibre V (z.1,x)) z.2
    EqOn (profileSoundFibre (closedProfileSpatialProduct T U V))
      (fun z => -(∑ i : Fin 3, soundPrincipal (axis i) (profileSoundFibre U z) (Dv i z))) S := by
  intro S Dv z hz
  let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  let lift : (Space × ℝ) →L[ℝ] (SpaceTime × ℝ) :=
    ((inr ℝ ℝ Space).comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)
  let A := soundFibreEquiv.toContinuousLinearMap
  have hw : w ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hpath : HasFDerivAt (fun x : Space × ℝ => ((z.1,x.1),x.2)) lift z.2 := by
    have hleft : HasFDerivAt (fun x : Space × ℝ => (z.1,x.1))
        ((inr ℝ ℝ Space).comp (fst ℝ Space ℝ)) z.2 :=
      (hasFDerivAt_prodMk_right z.1 z.2.1).comp z.2 (fst ℝ Space ℝ).hasFDerivAt
    exact hleft.prodMk (snd ℝ Space ℝ).hasFDerivAt
  have hIn (x : Space × ℝ) : ((z.1,x.1),x.2) ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hslice : HasFDerivAt (fun x : Space × ℝ => V ((z.1,x.1),x.2))
      ((fderivWithin ℝ V Ω w).comp lift) z.2 :=
    (hV w hw).hasFDerivWithinAt.comp_hasFDerivAt z.2 hpath
      (Filter.Eventually.of_forall hIn)
  have hF : HasFDerivAt (fun x : Space × ℝ => profileSoundFibre V (z.1,x))
      (A.comp ((fderivWithin ℝ V Ω w).comp lift)) z.2 := A.hasFDerivAt.comp z.2 hslice
  have hDv (i : Fin 3) : Dv i z =
      soundFibreEquiv (fderivWithin ℝ V Ω w ((0,axis i),0)) := by
    change fderiv ℝ (fun x => profileSoundFibre V (z.1,x)) z.2 (axis i,0) = _
    rw [hF.fderiv]
    rfl
  change soundFibreEquiv (soundSpaceOperator (U w)
    ((fderivWithin ℝ V Ω w).comp (inl ℝ SpaceTime ℝ))) = _
  rw [soundSpaceOperator_eq_fibre_principal]
  simp only [comp_apply,hDv]
  rfl

set_option maxHeartbeats 5200000 in
/-- One genuine slow product costs one physical space direction, including at
the two one-sided time faces. The second factor carries the measured weight. -/
theorem closedProfileSpatialProduct_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (U V : SoundProfile) (t : Icc (0:ℝ) T) (m k oU oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) j t) x l‖ ≤
        C j * weight (l+j+oU) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre V) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+oV) a r) →
    let W := profileSoundFibre (closedProfileSpatialProduct T U V)
    let J := profileSlabTimeWordJet d q W k t m
    ContDiffOn ℝ ∞ W S ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (18 * ∑ j ∈ range (k+1), C j * H (k-j)) * weight (m+k+oU+oV+1) a r := by
  intro Ω S d hU hV hC hH hUJet hVJet W J
  let U' := profileSoundFibre U
  let V' := profileSoundFibre V
  have hU' : ContDiffOn ℝ ∞ U' S := profileSoundFibre_contDiffOn hU
  have hV' : ContDiffOn ℝ ∞ V' S := profileSoundFibre_contDiffOn hV
  let Dv (i : Fin 3) (z : ℝ × (Space × ℝ)) :=
    directional (d i.castSucc) (fun x => V' (z.1,x)) z.2
  have hd (i : Fin 3) : d i.castSucc = (axis i,0) := by simp [d,transverseLabelAngleAxis]
  have hDv (i : Fin 3) : ContDiffOn ℝ ∞ (Dv i) S :=
    (profileSlabTimeSlice_directional hT (d i.castSucc) hV' k t).1
  let B (i : Fin 3) := -(soundPrincipal (axis i))
  let f (i : Fin 3) (z : ℝ × (Space × ℝ)) := B i (U' z) (Dv i z)
  have hf (i : Fin 3) : ContDiffOn ℝ ∞ (f i) S :=
    ((B i).contDiff.comp_contDiffOn hU').clm_apply (hDv i)
  have hRead : EqOn W (fun z => ∑ i : Fin 3, f i z) S := by
    intro z hz
    have h := profileSoundFibre_closedSpatialProduct_eq (T := T) U V (hV.differentiableOn (by simp)) hz
    simp only [f,B,Dv,hd,neg_apply,sum_neg_distrib]
    exact h
  have hW : ContDiffOn ℝ ∞ W S :=
    (ContDiffOn.sum (s := univ) (f := f) (fun i _ => hf i)).congr hRead
  have hTsum : profileSlabTimeSlice T W k t = profileSlabTimeSlice T
      (fun z => ∑ i : Fin 3, f i z) k t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,x) ∈ S from ⟨hs,mem_univ _⟩)) t.property
  let wgt := weight (m+k+oU+oV+1) a r
  let Jf (i : Fin 3) := profileSlabTimeWordJet d q (f i) k t m
  have hTerm (i : Fin 3) : MemLp (Jf i) p ν ∧ lpNorm (Jf i) p ν ≤
      (∑ j ∈ range (k+1), 6*C j*H (k-j))*wgt := by
    have hDjet (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m) :
        let A := profileSlabTimeWordJet d q (Dv i) j t l
        MemLp A p ν ∧ lpNorm A p ν ≤ H j * weight (l+j+(oV+1)) a r := by
      obtain ⟨hm,hM⟩ := hVJet j hj (l+1) (Nat.succ_le_succ hl)
      obtain ⟨hmd,hdle⟩ := memLp_and_lpNorm_profileSlabTimeWordJet_directional_le hT d i.castSucc q hV' l j t hm
      exact ⟨hmd,hdle.trans (by simpa only [show l+1+j+oV = l+j+(oV+1) by omega] using hM)⟩
    have hNorm : ‖B i‖ ≤ 2 := by
      rw [show B i = -soundPrincipal (axis i) from rfl,ContinuousLinearMap.opNorm_neg]
      simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using
        soundPrincipal_norm_le (axis i)
    obtain ⟨hm,hM⟩ := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight
      hT hp d (B i) U' (Dv i) t m k oU (oV+1) q ha hr C H hU' (hDv i) hC hH hUJet hDjet
    have hwgt : 0 ≤ wgt := by dsimp only [wgt,weight]; positivity
    refine ⟨hm,hM.trans ?_⟩
    rw [show m+k+oU+(oV+1) = m+k+oU+oV+1 by omega]
    apply mul_le_mul_of_nonneg_right (sum_le_sum fun j hj => ?_) hwgt
    have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNorm (hC j hjk)) (show (0:ℝ) ≤ 3 by norm_num))
      (hH (k-j) (Nat.sub_le _ _))
    convert hh using 1
    ring
  have hArr : J = ∑ i : Fin 3, Jf i := by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T W k t) x m) = _
    rw [hTsum]
    exact profileSlabTimeWordJet_fun_sum hT univ d q f (fun i _ => hf i) k t m
  have hMem (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) := (hTerm i).1
  refine ⟨hW,?_⟩
  rw [hArr]
  refine ⟨memLp_finsetSum' _ hMem,(lpNorm_sum_le hMem hp).trans ?_⟩
  have hSix : (∑ j ∈ range (k+1), 6*C j*H (k-j)) = 6*(∑ j ∈ range (k+1), C j*H (k-j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  calc
    _ ≤ ∑ _i : Fin 3, (∑ j ∈ range (k+1), 6*C j*H (k-j))*wgt := sum_le_sum fun i _ => (hTerm i).2
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hSix,wgt]; ring

end ChaplyginBlowup.Acoustic
