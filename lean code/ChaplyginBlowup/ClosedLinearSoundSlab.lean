import ChaplyginBlowup.ClosedSlabSpatialRate
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SoundJetFormula
import ChaplyginBlowup.JointFromTimeDerivatives

/-! Joint regularity for the same closed-time solution of a first-order
linear sound equation. Its spatial traces and actual equation supply the
bootstrap from the one-sided time rate at both endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial word differentiates the original spatial slice at fixed time. -/
def spatialSliceWord (l : List Space) (u : SpaceTime → E) (z : SpaceTime) : E :=
  orderedDerivative l (fun x => u (z.1,x)) z.2

theorem spatialSliceWord_contDiffOn {T : ℝ} (hT : 0 < T) {u : SpaceTime → E}
    (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space))) (l : List Space) :
    ContDiffOn ℝ ∞ (spatialSliceWord l u) (Icc 0 T ×ˢ (univ : Set Space)) := by
  induction l with
  | nil => exact hu
  | cons d l ih =>
    exact (Ray.profile_timeJet_spatialSliceDerivative hT isOpen_univ ih 0).1.clm_apply contDiffOn_const

private def linearSoundRateWord (j : Option (Fin 3)) : List Space :=
  j.elim [] (fun i => [axis i])

/-- The linear first-order rate, with `none` representing its lower-order row. -/
def closedLinearSoundRate (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (F u : SpaceTime → AcousticFibre) (z : SpaceTime) : AcousticFibre :=
  F z + ∑ j, A j z (spatialSliceWord (linearSoundRateWord j) u z)

theorem closedLinearSoundRate_eq_rows (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (F u : SpaceTime → AcousticFibre) (z : SpaceTime) :
    closedLinearSoundRate A F u z = F z + (A none z (u z) +
      ∑ i : Fin 3, A (some i) z (spatialSliceWord [axis i] u z)) := by
  unfold closedLinearSoundRate
  rw [Fintype.sum_option]
  rfl

private theorem spatialSliceWord_contDiff {u : SpaceTime → E} (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (l : List Space) :
    ContDiff ℝ ∞ (fun x => spatialSliceWord l u (t,x)) :=
  contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hu.contDiffOn)

set_option backward.isDefEq.respectTransparency false in
private theorem spatialSliceWord_hasFDerivAt {u : SpaceTime → AcousticFibre} (l : List Space)
    (t : ℝ) (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (x : Space) :
    HasFDerivAt (fun y => spatialSliceWord l u (t,y))
      (soundSpatialDifferential (fun i => spatialSliceWord (axis i::l) u (t,x))) x := by
  have hd : DifferentiableAt ℝ (fun y => spatialSliceWord l u (t,y)) x :=
    (spatialSliceWord_contDiff t hu l).differentiable (by simp) x
  rw [← soundSpatialDifferential_eq_of_axes (fderiv ℝ (fun y => spatialSliceWord l u (t,y)) x)
    (fun i => spatialSliceWord (axis i::l) u (t,x)) (fun _ => rfl)]
  exact hd.hasFDerivAt

private theorem contDiffOn_listSum_finite {ι : Type*} {S : Set SpaceTime} {n : ℕ∞ω}
    (l : List ι) (u : ι → SpaceTime → AcousticFibre)
    (h : ∀ i ∈ l, ContDiffOn ℝ n (u i) S) :
    ContDiffOn ℝ n (fun z => (l.map (fun i => u i z)).sum) S := by
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil] using (contDiffOn_const (c := (0:AcousticFibre)))
  | cons i l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h i (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

set_option maxHeartbeats 9600000 in
private theorem spatialSliceWord_closedLinearSoundRate_eq
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (F u : SpaceTime → AcousticFibre) (l : List Space) (t : ℝ)
    (hA : ∀ j, ContDiff ℝ ∞ (fun x => A j (t,x)))
    (hF : ContDiff ℝ ∞ (fun x => F (t,x))) (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (x : Space) :
    spatialSliceWord l (closedLinearSoundRate A F u) (t,x) = spatialSliceWord l F (t,x)+
      ∑ j, ((derivativePartitions l).map (fun p =>
        spatialSliceWord p.1 (A j) (t,x) (spatialSliceWord (p.2++linearSoundRateWord j) u (t,x)))).sum := by
  let f (j : Option (Fin 3)) (y : Space) := A j (t,y) (spatialSliceWord (linearSoundRateWord j) u (t,y))
  have hfs (j : Option (Fin 3)) : ContDiff ℝ ∞ (f j) :=
    (hA j).clm_apply (spatialSliceWord_contDiff t hu (linearSoundRateWord j))
  change orderedDerivative l (fun y => F (t,y)+∑ j, f j y) x = _
  rw [orderedDerivative_add isOpen_univ l hF.contDiffOn (ContDiff.sum fun j _ => hfs j).contDiffOn (mem_univ x)]
  change spatialSliceWord l F (t,x)+orderedDerivative l (fun y => ∑ j, f j y) x = _
  rw [orderedDerivative_finset_sum isOpen_univ l Finset.univ f (fun j _ => (hfs j).contDiffOn) (mem_univ x)]
  apply congrArg (spatialSliceWord l F (t,x) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [show orderedDerivative l (f j) x = _ from
    orderedDerivative_clm_apply isOpen_univ l (hA j).contDiffOn
      (spatialSliceWord_contDiff t hu (linearSoundRateWord j)).contDiffOn (mem_univ x)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [spatialSliceWord,orderedDerivative_append_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 23000000 in
theorem contDiffOn_spatialWords_of_closedLinearSoundRate {T : ℝ} (hT : 0 < T)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre) (F u : SpaceTime → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ j, ContDiffOn ℝ ∞ (A j) S) → ContDiffOn ℝ ∞ F S →
    (∀ t : I, ContDiff ℝ ∞ (fun x => u (t,x))) →
    (∀ l, ContinuousOn (spatialSliceWord l u) S) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => u (s,x)) (closedLinearSoundRate A F u (t,x)) I (t:ℝ)) →
    (∀ l, ContDiffOn ℝ ∞ (spatialSliceWord l u) S) ∧
    ∀ l (t : I) x, HasDerivWithinAt (fun s => spatialSliceWord l u (s,x))
      (spatialSliceWord l (closedLinearSoundRate A F u) (t,x)) I (t:ℝ) := by
  intro I S hA hF hu hWords hRate
  let R := closedLinearSoundRate A F u
  let J (l : List Space) := spatialSliceWord l u
  let H (l : List Space) := spatialSliceWord l R
  have hAs (j : Option (Fin 3)) (t : I) : ContDiff ℝ ∞ (fun x => A j (t,x)) :=
    contDiffOn_univ.mp ((hA j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have hFs (t : I) : ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hRs (t : I) : ContDiff ℝ ∞ (fun x => R (t,x)) := (hFs t).add
    (ContDiff.sum fun j _ => (hAs j t).clm_apply (spatialSliceWord_contDiff t (hu t) (linearSoundRateWord j)))
  have hH (n : ℕ∞ω) (hn : n ≤ ∞) (hcont : ∀ l, ContDiffOn ℝ n (J l) S) (l : List Space) :
      ContDiffOn ℝ n (H l) S := by
    let term (j : Option (Fin 3)) (p : List Space × List Space) (z : SpaceTime) :=
      spatialSliceWord p.1 (A j) z (J (p.2++linearSoundRateWord j) z)
    have hterm (j : Option (Fin 3)) (p : List Space × List Space) : ContDiffOn ℝ n (term j p) S :=
      ((spatialSliceWord_contDiffOn hT (hA j) p.1).of_le hn).clm_apply (hcont (p.2++linearSoundRateWord j))
    have hSum (j : Option (Fin 3)) := contDiffOn_listSum_finite (derivativePartitions l) (term j) (fun p _ => hterm j p)
    refine (((spatialSliceWord_contDiffOn hT hF l).of_le hn).add
      (ContDiffOn.sum (s := Finset.univ) (fun j _ => hSum j))).congr ?_
    rintro ⟨t,x⟩ ⟨ht,_⟩
    exact spatialSliceWord_closedLinearSoundRate_eq A F u l t (fun j => hAs j ⟨t,ht⟩)
      (hFs ⟨t,ht⟩) (hu ⟨t,ht⟩) x
  have hHC (l : List Space) : ContinuousOn (H l) S :=
    (hH 0 (by simp) (fun k => contDiffOn_zero.mpr (hWords k)) l).continuousOn
  let X (u : SpaceTime → AcousticFibre) (l : List Space) (z : SpaceTime) :=
    soundSpatialDifferential (fun i => spatialSliceWord (axis i::l) u z)
  have hX {n : ℕ∞ω} (v : SpaceTime → AcousticFibre) (l : List Space)
      (h : ∀ m, ContDiffOn ℝ n (spatialSliceWord m v) S) : ContDiffOn ℝ n (X v l) S := by
    unfold X soundSpatialDifferential
    exact ContDiffOn.sum fun i _ => ((smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)).contDiff)
      |>.comp_contDiffOn (h (axis i::l))
  have hTime (l : List Space) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => J l (s,x)) (H l (t,x)) I (t:ℝ) := by
    induction l generalizing t x with
    | nil => exact hRate t x
    | cons d l ih =>
      have hG : ContinuousOn (X R l) S :=
        (hX R l (fun k => contDiffOn_zero.mpr (hHC k))).continuousOn
      have hD := hasDerivWithinAt_spatialSliceDerivative_of_timeRate hT.le isOpen_univ
        (J l) (H l) (X R l)
        (fun y _ => (spatialSliceWord_contDiff 0 (hu ⟨0,le_rfl,hT.le⟩) l).differentiable (by simp) y)
        (hHC l) hG (fun y _ r => spatialSliceWord_hasFDerivAt l r (hRs r) y)
        (fun y _ r => ih r y) x (mem_univ _) t
      have hApplied : HasDerivWithinAt (fun s => J (d::l) (s,x)) (X R l (t,x) d) I (t:ℝ) :=
        (ContinuousLinearMap.apply ℝ AcousticFibre d).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hD
      have hVal : X R l (t,x) d = H (d::l) (t,x) := by
        change soundSpatialDifferential (fun i => spatialSliceWord (axis i::l) R (t,x)) d =
          fderiv ℝ (fun y => spatialSliceWord l R (t,y)) x d
        rw [(spatialSliceWord_hasFDerivAt l t (hRs t) x).fderiv]
      rw [hVal] at hApplied
      exact hApplied
  refine ⟨?_,hTime⟩
  have hSmooth (n : ℕ) : ∀ l, ContDiffOn ℝ n (J l) S := by
    induction n with
    | zero => exact fun l => contDiffOn_zero.mpr (hWords l)
    | succ n ih =>
      intro l
      let D (z : SpaceTime) : SpaceTime →L[ℝ] AcousticFibre :=
        (fst ℝ ℝ Space).smulRight (H l z)+(X u l z).comp (snd ℝ ℝ Space)
      have hD (z : SpaceTime) (hz : z ∈ S) : HasFDerivWithinAt (J l) (D z) S z := by
        rcases z with ⟨t,x⟩
        exact hasFDerivWithinAt_of_time_and_space (convex_Icc (0:ℝ) T) (hHC l)
          (fun s hs y => hTime l ⟨s,hs⟩ y) hz.1 (spatialSliceWord_hasFDerivAt l t (hu ⟨t,hz.1⟩) x)
      have hDC : ContDiffOn ℝ n D S :=
        ((smulRightL ℝ SpaceTime AcousticFibre (fst ℝ ℝ Space)).contDiff.comp_contDiffOn
          (hH n (WithTop.coe_le_coe.mpr le_top) ih l)).add
          ((hX u l ih).clm_comp contDiffOn_const)
      rw [Nat.cast_succ]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
      intro z hz
      refine ⟨S,?_,by simp,D,hD,hDC⟩
      simpa only [insert_eq_of_mem hz] using (self_mem_nhdsWithin : S ∈ 𝓝[S] z)
  intro l
  exact contDiffOn_infty.mpr (fun n => hSmooth n l)

end ChaplyginBlowup.Acoustic
