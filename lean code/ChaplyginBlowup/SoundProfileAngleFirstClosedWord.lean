import ChaplyginBlowup.ClosedSlabAffineOrderedWords

/-! The longitudinal readout angles first, then takes the closed
spacetime word. For a spatial word followed by the retained time grade,
this is the corresponding word of the transverse time-slice array. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem orderedDerivative_append_aux (l k : List (Space × ℝ)) (f : Space × ℝ → E) :
    orderedDerivative (l++k) f = orderedDerivative l (orderedDerivative k f) := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append,orderedDerivative,ih]

set_option maxHeartbeats 10000000 in
theorem closedProfile_angleFirst_eq_timeSliceWord {T : ℝ} (hT : 0 < T)
    (F : SpaceTime × ℝ → E) (l : List Space) (k j : ℕ) (t : Icc (0:ℝ) T) (x : Space) (β : ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F' (z : ℝ × (Space × ℝ)) := F ((z.1,z.2.1),z.2.2)
    let A := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) F
    ContDiffOn ℝ ∞ F Ω →
    orderedDerivativeWithin S ((l.map fun d => (0,d))++List.replicate k ((1,0):SpaceTime))
      (fun z => A (z,β)) (t,x) =
    orderedDerivative ((l.map fun d => (d,0))++List.replicate j ((0,1):Space × ℝ))
      (profileSlabTimeSlice T F' k t) (x,β) := by
  intro I S Ω F' A hF
  let D := Space × ℝ
  let S' := I ×ˢ (univ : Set D)
  let a := List.replicate j ((0,1):D)
  let G (z : ℝ × D) := orderedDerivative a (fun y => F' (z.1,y)) z.2
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hA : ContDiffOn ℝ ∞ A Ω := orderedDerivativeWithin_contDiffOn hΩ hF _
  let assoc (z : ℝ × D) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have hAssoc : ContDiff ℝ ∞ assoc := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hMap : MapsTo assoc S' Ω := fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hF' : ContDiffOn ℝ ∞ F' S' := hF.comp hAssoc.contDiffOn hMap
  obtain ⟨hG,hTime⟩ := profileSlabTimeSlice_orderedSpatialWord hT F' hF' a k t
  let L : D →L[ℝ] (SpaceTime × ℝ) := ((inr ℝ ℝ Space).comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)
  have hGread (u : I) (y : D) : G (u,y) = A ((u,y.1),y.2) := by
    let z : SpaceTime × ℝ := (((u:ℝ),0),0)
    have hVal (w : D) : L w+z = (((u:ℝ),w.1),w.2) := by
      change (((0,w.1),w.2):SpaceTime × ℝ)+(((u:ℝ),0),0) = (((u:ℝ),w.1),w.2)
      simp only [Prod.mk_add_mk,zero_add,add_zero]
    have hLmap : MapsTo (fun w : D => L w+z) univ Ω := fun w _ => by
      change L w+z ∈ Ω
      rw [hVal]
      exact ⟨⟨u.property,mem_univ _⟩,mem_univ _⟩
    have h := orderedDerivativeWithin_affine_pullback uniqueDiffOn_univ hΩ L z hLmap hF a (mem_univ y)
    have hEq : (fun w : D => F (L w+z)) = fun w => F' (u,w) := by
      funext w
      exact congrArg F (hVal w)
    have hAxes : a.map (fun d => L d) = List.replicate j ((0,1):SpaceTime × ℝ) := by
      have h : L ((0,1):D) = ((0,1):SpaceTime × ℝ) := rfl
      simp only [a,List.map_replicate,h]
    change orderedDerivativeWithin univ a (fun w => F (L w+z)) y =
      orderedDerivativeWithin Ω (a.map fun d => L d) F (L y+z) at h
    rw [hEq,hAxes] at h
    have he := orderedDerivativeWithin_eqOn_open (s := (univ : Set D)) isOpen_univ Subset.rfl a
      (fun w => F' (u,w)) (mem_univ y)
    rw [he,hVal] at h
    exact h
  have hA' : ContDiffOn ℝ ∞ (fun z : SpaceTime => A (z,β)) S :=
    hA.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have hRead : profileSlabTimeSlice T (fun z : SpaceTime => A (z,β)) k t =
      fun y => profileSlabTimeSlice T G k t (y,β) := by
    funext y
    exact iteratedDerivWithin_congr (fun u hu => (hGread ⟨u,hu⟩ (y,β)).symm) t.property
  let u := profileSlabTimeSlice T G k t
  have hU : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hG k t
  let L' : Space →L[ℝ] D := inl ℝ Space ℝ
  have hSpace : orderedDerivative l (fun y => u (y,β)) x =
      orderedDerivative (l.map fun d => (d,0)) u (x,β) := by
    have hVal (y : Space) : L' y+(0,β) = (y,β) := by
      change ((y,0):D)+(0,β) = (y,β)
      simp only [Prod.mk_add_mk,zero_add,add_zero]
    have h := orderedDerivativeWithin_affine_pullback (S := (univ : Set Space)) (U := (univ : Set D))
      uniqueDiffOn_univ uniqueDiffOn_univ L' (0,β) (fun _ _ => mem_univ _) hU.contDiffOn l (mem_univ x)
    have hEq : (fun y : Space => u (L' y+(0,β))) = fun y => u (y,β) :=
      funext fun y => congrArg u (hVal y)
    rw [hEq] at h
    have hLeft := orderedDerivativeWithin_eqOn_open (s := (univ : Set Space)) isOpen_univ Subset.rfl l
      (fun y => u (y,β)) (mem_univ x)
    have hRight := orderedDerivativeWithin_eqOn_open (s := (univ : Set D)) isOpen_univ Subset.rfl
      (l.map fun d => L' d) u (mem_univ (L' x+(0,β)))
    change orderedDerivativeWithin univ l (fun y => u (y,β)) x =
      orderedDerivativeWithin univ (l.map fun d => L' d) u (L' x+(0,β)) at h
    rw [hLeft,hRight] at h
    rw [hVal] at h
    exact h
  rw [← profileSlabTimeSlice_eq_closedOrderedWord hT hA' l k t x,hRead,hSpace,orderedDerivative_append_aux]
  change orderedDerivative (l.map fun d => (d,0)) (profileSlabTimeSlice T G k t) (x,β) = _
  rw [hTime]

end ChaplyginBlowup.Acoustic
