import ChaplyginBlowup.SoundProfilePretransverseAcousticReadout
import ChaplyginBlowup.SoundProfileSpatialProductMeasuredLeft

/-! The acoustic readout retains the true time derivative of the incoming
longitudinal profile. Its two spatial products use the measured profile
factor and the pointwise bounds for the original background. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 12000000 in
theorem closedProfileSlowLinearization_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Z : SpaceTime → SoundState) (P : SoundProfile) (t : Icc (0:ℝ) T)
    (m k o : ℕ) (q : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let Z' : SoundProfile := Z ∘ Prod.fst
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ P Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre Z') j t) x l‖ ≤ C j*weight (l+j) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre P) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j * weight (l+j+o) a r) →
    (let J := profileSlabTimeWordJet d q (profileSoundFibre P) (k+1) t m;
      MemLp J p ν ∧ lpNorm J p ν ≤ H (k+1)*weight (m+(k+1)+o) a r) →
    let J := profileSlabTimeWordJet d q (profileSoundFibre (closedProfileSlowLinearization T Z P)) k t m
    MemLp J p ν ∧ lpNorm J p ν ≤
      (H (k+1)+36*∑ j ∈ range (k+1), C j*H (k-j))*weight (m+k+o+1) a r := by
  intro I S Ω d Z' hZ hP hC hH hBack hProfile hTime J
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hZ' : ContDiffOn ℝ ∞ Z' Ω := hZ.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  let D (w : SpaceTime × ℝ) := fderivWithin ℝ P Ω w ((1,0),0)
  have hD : ContDiffOn ℝ ∞ D Ω :=
    (hP.fderivWithin hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hFibreRate (s : I) (x : Space × ℝ) :
      HasDerivWithinAt (fun u => profileSoundFibre P (u,x)) (profileSoundFibre D (s,x)) I (s:ℝ) := by
    let path (u : ℝ) : SpaceTime × ℝ := ((u,x.1),x.2)
    have hPath : HasDerivWithinAt path (((1,0),0):SpaceTime × ℝ) I (s:ℝ) :=
      ((hasDerivAt_id (s:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (s:ℝ) I x.1)).prodMk
        (hasDerivWithinAt_const (s:ℝ) I x.2)
    have hMaps : MapsTo path I Ω := fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
    have hRate := ((hP.differentiableOn (by simp)) (path s) (hMaps s.property)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt (s:ℝ) hPath hMaps
    exact soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (s:ℝ) hRate
  have hTimeRead : profileSlabTimeSlice T (profileSoundFibre D) k t =
      profileSlabTimeSlice T (profileSoundFibre P) (k+1) t := by
    funext x
    change iteratedDerivWithin k (fun u => profileSoundFibre D (u,x)) I t =
      iteratedDerivWithin (k+1) (fun u => profileSoundFibre P (u,x)) I t
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr (fun u hu =>
      ((hFibreRate ⟨u,hu⟩ x).derivWithin (uniqueDiffOn_Icc hT u hu)).symm) t.property
  obtain ⟨hA,hmA,hbA⟩ := closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp Z' P t m k 0 o q ha hr C H
    hZ' hP hC hH (fun j hj l hl => by simpa only [add_zero] using hBack j hj l (hl.trans (Nat.le_succ m))) hProfile
  obtain ⟨hB,hmB,hbB⟩ := closedProfileSpatialProduct_measuredLeft_mixedWord_le_totalWeight hT hp P Z' t m k o 0 q ha hr H C
    hP hZ' hH hC (fun j hj l hl => hProfile j hj l (hl.trans (Nat.le_succ m)))
    (fun j hj l hl => by simpa only [add_zero] using hBack j hj l hl)
  let A := profileSoundFibre (closedProfileSpatialProduct T Z' P)
  let B := profileSoundFibre (closedProfileSpatialProduct T P Z')
  let parts : Fin 3 → ℝ × (Space × ℝ) → AcousticFibre := ![profileSoundFibre D,A,B]
  let slab := I ×ˢ (univ : Set (Space × ℝ))
  have hParts (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : ContDiffOn ℝ ∞ (parts i) slab := by
    fin_cases i
    · exact profileSoundFibre_contDiffOn hD
    · exact hA
    · exact hB
  have hRead : EqOn (profileSoundFibre (closedProfileSlowLinearization T Z P))
      (fun z => ∑ i : Fin 3, parts i z) slab := by
    intro z hz
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    have hw : w ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
    have hMap : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hw => hw.1
    have hLift : (fderivWithin ℝ Z' Ω w).comp (inl ℝ SpaceTime ℝ) = fderivWithin ℝ Z S w.1 := by
      have hf := ((hZ.differentiableOn (by simp)) w.1 hw.1).hasFDerivWithinAt.comp w
        (fst ℝ SpaceTime ℝ).hasFDerivAt.hasFDerivWithinAt hMap
      rw [show fderivWithin ℝ Z' Ω w = _ from hf.fderivWithin (hΩ _ hw)]
      exact ContinuousLinearMap.ext (fun _ => rfl)
    simp only [Fin.sum_univ_three,parts,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    change soundFibreEquiv (closedProfileSlowLinearization T Z P w) =
      soundFibreEquiv (D w)+soundFibreEquiv (closedProfileSpatialProduct T Z' P w)+
        soundFibreEquiv (closedProfileSpatialProduct T P Z' w)
    rw [← map_add,← map_add]
    congr 1
    unfold closedProfileSlowLinearization soundJetResidual closedProfileSpatialProduct
    rw [hLift]
    rfl
  have hSlice : profileSlabTimeSlice T (profileSoundFibre (closedProfileSlowLinearization T Z P)) k t =
      profileSlabTimeSlice T (fun z => ∑ i : Fin 3, parts i z) k t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,x) ∈ slab from ⟨hs,mem_univ _⟩)) t.property
  let jets (F : ℝ × (Space × ℝ) → AcousticFibre) := profileSlabTimeWordJet d q F k t m
  have hJ : J = jets (profileSoundFibre D)+jets A+jets B := by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (closedProfileSlowLinearization T Z P)) k t) x m) = _
    rw [hSlice]
    have hSum := profileSlabTimeWordJet_fun_sum hT univ d q parts hParts k t m
    exact hSum.trans (Fin.sum_univ_three (fun i : Fin 3 => jets (parts i)))
  have hDJ : jets (profileSoundFibre D) = profileSlabTimeWordJet d q (profileSoundFibre P) (k+1) t m := by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre D) k t) x m) =
      (fun x => q • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre P) (k+1) t) x m)
    rw [hTimeRead]
  rw [hJ,hDJ]
  refine ⟨(hTime.1.add hmA).add hmB,(lpNorm_add_le (hTime.1.add hmA) hp).trans ?_⟩
  have hDA : lpNorm (profileSlabTimeWordJet d q (profileSoundFibre P) (k+1) t m+jets A) p ν ≤
      lpNorm (profileSlabTimeWordJet d q (profileSoundFibre P) (k+1) t m) p ν+lpNorm (jets A) p ν :=
    lpNorm_add_le hTime.1 hp
  refine (add_le_add hDA (le_refl (lpNorm (jets B) p ν))).trans ?_
  refine (add_le_add (add_le_add hTime.2 hbA) hbB).trans_eq ?_
  simp only [add_zero,show m+(k+1)+o = m+k+o+1 by omega]
  ring

end ChaplyginBlowup.Acoustic
