import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! The true fast product on the same closed physical cylinder. It
uses the phase-dependent principal matrix and one angular derivative. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem profileFastProduct_fibre_eq (b : Space) (U W : SoundState) :
    soundFibreEquiv (profileFastProduct b U W) =
      -(soundPrincipal b (soundFibreEquiv U) (soundFibreEquiv W)) := by
  rw [profileFastProduct,map_sub,map_smul,map_smul,soundPrincipal_apply,acousticPrincipal_apply]
  change ⟪b,U.fst⟫_ℝ • soundFibreEquiv W -
      U.snd • energyPairMap (⟪b,W.fst⟫_ℝ,W.snd • b) =
    -(-⟪U.fst,b⟫_ℝ • soundFibreEquiv W +
      U.snd • energyPairMap (⟪b,W.fst⟫_ℝ,W.snd • b))
  rw [real_inner_comm U.fst b,neg_add,neg_smul,neg_neg,sub_eq_add_neg]

/-- The angular derivative read on the same closed physical slab. -/
def closedProfileAngleDerivative (T : ℝ) (V : SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  fderivWithin ℝ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) w (0,1)

set_option maxHeartbeats 2400000 in
theorem profileSoundFibre_closedAngleDerivative_eq {T : ℝ} (V : SoundProfile)
    (hV : ContDiffOn ℝ ∞ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let Dv (z : ℝ × (Space × ℝ)) :=
      directional ((0,1) : Space × ℝ) (fun x => profileSoundFibre V (z.1,x)) z.2
    EqOn (profileSoundFibre (closedProfileAngleDerivative T V)) Dv S := by
  intro S Dv z hz
  let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  let L := soundFibreEquiv.toContinuousLinearMap
  let V' := profileSoundFibre V
  have hVf : ContDiffOn ℝ ∞ V' S := profileSoundFibre_contDiffOn hV
  have hs : DifferentiableAt ℝ (fun x : Space × ℝ => V' (z.1,x)) z.2 := by
    have hPath : ContDiff ℝ ∞ (fun x : Space × ℝ => (z.1,x)) := contDiff_const.prodMk contDiff_id
    exact ((hVf.comp hPath.contDiffOn (fun x _ => ⟨hz.1,mem_univ x⟩)).differentiableOn
      (by simp) z.2 (mem_univ _)).differentiableAt Filter.univ_mem
  have hLift : HasFDerivAt (fun θ : ℝ => (z.2.1,θ)) (inr ℝ Space ℝ) z.2.2 :=
    hasFDerivAt_prodMk_right z.2.1 z.2.2
  have hf : HasFDerivAt (fun θ : ℝ => V' (z.1,(z.2.1,θ)))
      ((fderiv ℝ (fun x : Space × ℝ => V' (z.1,x)) z.2).comp (inr ℝ Space ℝ)) z.2.2 := by
    have hc := hs.hasFDerivAt.comp z.2.2 hLift
    exact hc
  have hw : w ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hP (θ : ℝ) : ((z.1,z.2.1),θ) ∈ Ω := ⟨hw.1,mem_univ θ⟩
  have hd : HasFDerivAt (fun θ : ℝ => V ((z.1,z.2.1),θ))
      ((fderivWithin ℝ V Ω w).comp (inr ℝ SpaceTime ℝ)) z.2.2 :=
    ((hV.differentiableOn (by simp)) w hw).hasFDerivWithinAt.comp_hasFDerivAt z.2.2
      (hasFDerivAt_prodMk_right (z.1,z.2.1) z.2.2) (Filter.Eventually.of_forall hP)
  have hEq := hf.fderiv.symm.trans (L.hasFDerivAt.comp z.2.2 hd).fderiv
  exact (congrArg (fun A : ℝ →L[ℝ] AcousticFibre => A 1) hEq).symm

/-- The closed angular bilinear term of the finite order source. -/
def closedProfileFastProduct (T : ℝ) (b : SpaceTime → Space) (U V : SoundProfile)
    (w : SpaceTime × ℝ) : SoundState :=
  profileFastProduct (b w.1) (U w) (closedProfileAngleDerivative T V w)

theorem profileSoundFibre_closedFastProduct_eq {T : ℝ} (b : SpaceTime → Space) (U V : SoundProfile)
    (hV : ContDiffOn ℝ ∞ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let Dv (z : ℝ × (Space × ℝ)) :=
      directional ((0,1) : Space × ℝ) (fun x => profileSoundFibre V (z.1,x)) z.2
    EqOn (profileSoundFibre (closedProfileFastProduct T b U V))
      (fun z => (-soundPrincipal (b (z.1,z.2.1)) (profileSoundFibre U z)) (Dv z)) S := by
  intro S Dv z hz
  let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have hAngle : soundFibreEquiv (closedProfileAngleDerivative T V w) = Dv z :=
    profileSoundFibre_closedAngleDerivative_eq (T := T) V hV hz
  change soundFibreEquiv (profileFastProduct (b w.1) (U w) (closedProfileAngleDerivative T V w)) =
    (-soundPrincipal (b (z.1,z.2.1)) (profileSoundFibre U z)) (Dv z)
  rw [profileFastProduct_fibre_eq,hAngle,neg_apply]
  rfl

set_option maxHeartbeats 4200000 in
theorem closedProfileAngleProduct_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : ℝ × (Space × ℝ) → AcousticFibre →L[ℝ] AcousticFibre)
    (V : SoundProfile) (W : ℝ × (Space × ℝ) → AcousticFibre)
    (t : Icc (0:ℝ) T) (m k oA oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ V Ω →
    EqOn W (fun z => A z (profileSoundFibre (closedProfileAngleDerivative T V) z)) S →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T A j t) x l‖ ≤ C j * weight (l+j+oA) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre V) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+oV) a r) →
    let J := profileSlabTimeWordJet d q W k t m
    ContDiffOn ℝ ∞ W S ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (∑ j ∈ range (k+1), 3 * C j * H (k-j)) * weight (m+k+oA+oV+1) a r := by
  intro Ω S d hA hV hRead hC hH hAJet hVJet J
  let V' := profileSoundFibre V
  let i : Fin 4 := Fin.last 3
  have hd : d i = ((0,1) : Space × ℝ) := by
    change transverseLabelAngleAxis (Fin.last 3) = _
    rw [transverseLabelAngleAxis,Fin.lastCases_last]
  let Dv (z : ℝ × (Space × ℝ)) := directional (d i) (fun x => V' (z.1,x)) z.2
  have hV' : ContDiffOn ℝ ∞ V' S := profileSoundFibre_contDiffOn hV
  have hDv : ContDiffOn ℝ ∞ Dv S := (profileSlabTimeSlice_directional hT (d i) hV' k t).1
  let out (z : ℝ × (Space × ℝ)) := A z (Dv z)
  have hEq : EqOn W out S := by
    intro z hz
    change W z = A z (directional (d i) (fun x => V' (z.1,x)) z.2)
    rw [hd]
    have h := profileSoundFibre_closedAngleDerivative_eq (T := T) V hV hz
    exact (hRead hz).trans (congrArg (A z) h)
  have hSmooth : ContDiffOn ℝ ∞ W S := (hA.clm_apply hDv).congr hEq
  have hTOut : profileSlabTimeSlice T W k t = profileSlabTimeSlice T out k t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hEq (show (s,x) ∈ S from ⟨hs,mem_univ _⟩)) t.property
  have hDJet (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m) :
      let J := profileSlabTimeWordJet d q Dv j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+(oV+1)) a r := by
    obtain ⟨hm,hM⟩ := hVJet j hj (l+1) (Nat.succ_le_succ hl)
    obtain ⟨hm',hM'⟩ := memLp_and_lpNorm_profileSlabTimeWordJet_directional_le hT d i q hV' l j t hm
    exact ⟨hm',hM'.trans (by simpa only [show l+1+j+oV = l+j+(oV+1) by omega] using hM)⟩
  have h := memLp_and_lpNorm_profileSlabTimeWordJet_clm_apply_le_totalWeight hT hp d A Dv
    t m k oA (oV+1) q ha hr C H hA hDv hC hH hAJet hDJet
  refine ⟨hSmooth,?_⟩
  change MemLp (fun x => q • orderedWordJet d (profileSlabTimeSlice T W k t) x m) p ν ∧
    lpNorm (fun x => q • orderedWordJet d (profileSlabTimeSlice T W k t) x m) p ν ≤ _
  rw [hTOut]
  simpa only [show m+k+oA+(oV+1) = m+k+oA+oV+1 by omega] using h

/-- The fast product retains just one angular shift and keeps the
actual phase-dependent coefficient in the mixed Leibniz sum. -/
theorem closedProfileFastProduct_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (b : SpaceTime → Space) (U V : SoundProfile) (t : Icc (0:ℝ) T) (m k oA oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let A (z : ℝ × (Space × ℝ)) := -soundPrincipal (b (z.1,z.2.1)) (profileSoundFibre U z)
    ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ V Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T A j t) x l‖ ≤ C j * weight (l+j+oA) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre V) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+oV) a r) →
    let W := profileSoundFibre (closedProfileFastProduct T b U V)
    let J := profileSlabTimeWordJet d q W k t m
    ContDiffOn ℝ ∞ W S ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (∑ j ∈ range (k+1), 3 * C j * H (k-j)) * weight (m+k+oA+oV+1) a r := by
  intro Ω S d A hA hV hC hH hAJet hVJet W J
  refine closedProfileAngleProduct_mixedWord_le_totalWeight hT hp A V W t m k oA oV q ha hr C H
    hA hV ?_ hC hH hAJet hVJet
  intro z _
  let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  change soundFibreEquiv (profileFastProduct (b w.1) (U w) (closedProfileAngleDerivative T V w)) =
    (-soundPrincipal (b w.1) (soundFibreEquiv (U w))) (soundFibreEquiv (closedProfileAngleDerivative T V w))
  rw [profileFastProduct_fibre_eq,neg_apply]

end ChaplyginBlowup.Acoustic
