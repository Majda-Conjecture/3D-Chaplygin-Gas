import ChaplyginBlowup.ProfileClosedSlabTimeSlices

/-! Pull every Eulerian time derivative back along the same forward flow.
In labels the next time grade costs at most one spatial derivative;
the angular coordinate of that derivative is zero. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 21200000 in
theorem profile_eulerianTimeJet_pullback_recurrence {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space)
    (u : ℝ × (Space × ℝ) → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set (Space × ℝ))
    ContDiffOn ℝ ∞ u S →
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) y, HasDerivWithinAt (fun r => X (r,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
    let J (j : ℕ) (z : ℝ × (Space × ℝ)) := iteratedDerivWithin j (fun r => U (r,z.2)) I z.1
    let L (j : ℕ) (z : ℝ × (Space × ℝ)) := J j (z.1,(X (z.1,z.2.1),z.2.2))
    let A (t : ℝ) (y : Space) := (fderiv ℝ (fun x => Y (t,x)) (X (t,y))) (v (t,X (t,y)))
    EqOn (L 0) u S ∧ (∀ j, ContDiffOn ℝ ∞ (L j) S) ∧
      ∀ j (t : I) y θ,
        L (j+1) (t,(y,θ)) = derivWithin (fun r => L j (r,(y,θ))) I t -
          fderiv ℝ (fun p => L j (t,p)) (y,θ) (A t y,0) := by
  intro I S hu hX hY hPath hYX hXY U J L A
  let lift (Z : SpaceTime → Space) (z : ℝ × (Space × ℝ)) : ℝ × (Space × ℝ) :=
    (z.1,(Z (z.1,z.2.1),z.2.2))
  have hLift {Z : SpaceTime → Space} (hZ : ContDiffOn ℝ ∞ Z (I ×ˢ (univ : Set Space))) :
      ContDiffOn ℝ ∞ (lift Z) S := by
    have hInput : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact contDiff_fst.contDiffOn.prodMk
      ((hZ.comp hInput.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hMap (Z : SpaceTime → Space) : MapsTo (lift Z) S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hU : ContDiffOn ℝ ∞ U S := hu.comp (hLift hY) (hMap Y)
  have hJ (j : ℕ) : ContDiffOn ℝ ∞ (J j) S := profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hU j
  have hL (j : ℕ) : ContDiffOn ℝ ∞ (L j) S := (hJ j).comp (hLift hX) (hMap X)
  refine ⟨?_,hL,?_⟩
  · intro z hz
    change iteratedDerivWithin 0 (fun r => U (r,(X (z.1,z.2.1),z.2.2))) I z.1 = _
    rw [iteratedDerivWithin_zero]
    change u (z.1,(Y (z.1,X (z.1,z.2.1)),z.2.2)) = u z
    rw [hYX ⟨z.1,hz.1⟩ z.2.1]
  · intro j t y θ
    let x := X (t,y)
    let z : ℝ × (Space × ℝ) := (t,(x,θ))
    let d : Space × ℝ := (v (t,x),0)
    let D := fderivWithin ℝ (J j) S z
    let P (r : ℝ) : ℝ × (Space × ℝ) := (r,(X (r,y),θ))
    let Q (r : ℝ) : ℝ × (Space × ℝ) := (r,(x,θ))
    have hZ : z ∈ S := ⟨t.property,mem_univ _⟩
    have hD : HasFDerivWithinAt (J j) D S z := ((hJ j).differentiableOn (by simp) z hZ).hasFDerivWithinAt
    have hP : HasDerivWithinAt P (1,d) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk ((hPath t y).prodMk (hasDerivWithinAt_const _ _ θ))
    have hQ : HasDerivWithinAt Q (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ (x,θ))
    have hPD := (show HasFDerivWithinAt (J j) D S (P t) from hD).comp_hasDerivWithinAt (t:ℝ) hP
      (show MapsTo P I S from fun _ hs => ⟨hs,mem_univ _⟩)
    have hQD := (show HasFDerivWithinAt (J j) D S (Q t) from hD).comp_hasDerivWithinAt (t:ℝ) hQ
      (show MapsTo Q I S from fun _ hs => ⟨hs,mem_univ _⟩)
    have hUnique := uniqueDiffOn_Icc hT t t.property
    have hTime : derivWithin (fun r => L j (r,(y,θ))) I t = D (1,d) := hPD.derivWithin hUnique
    have hNext : L (j+1) (t,(y,θ)) = D (1,0) := by
      change iteratedDerivWithin (j+1) (fun r => U (r,(x,θ))) I t = _
      rw [iteratedDerivWithin_succ]
      exact hQD.derivWithin hUnique
    have hSlice : HasFDerivAt (fun p => J j (t,p)) (D.comp (inr ℝ ℝ (Space × ℝ))) (x,θ) := by
      have hAff : HasFDerivWithinAt (fun p : Space × ℝ => ((t:ℝ),p))
          (inr ℝ ℝ (Space × ℝ)) univ (x,θ) := (hasFDerivAt_prodMk_right (t:ℝ) (x,θ)).hasFDerivWithinAt
      exact hasFDerivWithinAt_univ.mp (hD.comp (x,θ) hAff (fun _ _ => ⟨t.property,mem_univ _⟩))
    let yMap (p : Space × ℝ) := (Y (t,p.1),p.2)
    have hySlice : ContDiff ℝ ∞ (fun x : Space => Y (t,x)) := contDiffOn_univ.mp
      (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
    have hLslice : ContDiff ℝ ∞ (fun p : Space × ℝ => L j (t,p)) := contDiffOn_univ.mp
      ((hL j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
    let Dy := fderiv ℝ (fun x : Space => Y (t,x)) x
    have hfst : HasFDerivAt (Prod.fst : Space × ℝ → Space) (fst ℝ Space ℝ) (x,θ) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : Space × ℝ → ℝ) (snd ℝ Space ℝ) (x,θ) := hasFDerivAt_snd
    have hDy : HasFDerivAt (fun x : Space => Y (t,x)) Dy x :=
      ((hySlice.differentiable (by simp)) x).hasFDerivAt
    have hYFst : HasFDerivAt ((fun x : Space => Y (t,x)) ∘ (Prod.fst : Space × ℝ → Space))
        (Dy.comp (fst ℝ Space ℝ)) (x,θ) := HasFDerivAt.comp (x,θ) hDy hfst
    have hyDer : HasFDerivAt yMap ((Dy.comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)) (x,θ) := by
      change HasFDerivAt (fun p : Space × ℝ => (((fun x : Space => Y (t,x)) ∘ Prod.fst) p,Prod.snd p))
        ((Dy.comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)) (x,θ)
      exact hYFst.prodMk hsnd
    have hyVal : yMap (x,θ) = (y,θ) := by change (Y (t,X (t,y)),θ) = (y,θ); rw [hYX t y]
    have hComp : (fun p : Space × ℝ => L j (t,p)) ∘ yMap = fun p => J j (t,p) := by
      funext p
      change J j (t,(X (t,Y (t,p.1)),p.2)) = J j (t,p)
      rw [hXY t p.1]
    have hDcomp := (((hLslice.differentiable (by simp)) (yMap (x,θ))).hasFDerivAt.comp (x,θ) hyDer)
    rw [hComp,hyVal] at hDcomp
    have hSpace : fderiv ℝ (fun p : Space × ℝ => L j (t,p)) (y,θ) (A t y,0) = D (0,d) := by
      have he := congrArg (fun T' : Space × ℝ →L[ℝ] E => T' d) (hDcomp.fderiv.symm.trans hSlice.fderiv)
      change fderiv ℝ (fun p : Space × ℝ => L j (t,p)) (y,θ) (A t y,0) = D (0,d) at he
      exact he
    rw [hNext,hTime,hSpace,eq_sub_iff_add_eq,← map_add]
    congr 1
    simp

end ChaplyginBlowup.Ray
