import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! Pull ordered within derivatives through a fixed affine change of
coordinates, and identify the mixed word with its closed time slice. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {D X E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orderedDerivativeWithin_affine_pullback {S : Set D} {U : Set X}
    (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U) (L : D →L[ℝ] X) (c : X)
    (hMap : MapsTo (fun x => L x+c) S U) {f : X → E} (hf : ContDiffOn ℝ ∞ f U) (ds : List D) :
    EqOn (orderedDerivativeWithin S ds (fun x => f (L x+c)))
      (fun x => orderedDerivativeWithin U (ds.map fun d => L d) f (L x+c)) S := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro x hx
    let F := orderedDerivativeWithin U (ds.map fun e => L e) f
    have hF := ((orderedDerivativeWithin_contDiffOn hU hf (ds.map fun e => L e)).differentiableOn (by simp)
      (L x+c) (hMap hx)).hasFDerivWithinAt
    have hL := (L.hasFDerivAt.add_const c).hasFDerivWithinAt (s := S) (x := x)
    have h := (hF.comp x hL hMap).fderivWithin (hS x hx)
    change fderivWithin ℝ (orderedDerivativeWithin S ds (fun z => f (L z+c))) S x d =
      fderivWithin ℝ F U (L x+c) (L d)
    have he : EqOn (orderedDerivativeWithin S ds (fun z => f (L z+c))) (fun z => F (L z+c)) S := ih
    rw [fderivWithin_congr' he hx]
    exact congrArg (fun A : D →L[ℝ] E => A d) h

private theorem orderedDerivativeWithin_append_aux {S : Set X} (l k : List X) (f : X → E) :
    orderedDerivativeWithin S (l++k) f = orderedDerivativeWithin S l (orderedDerivativeWithin S k f) := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,orderedDerivativeWithin,ih]

private theorem orderedDerivativeWithin_real_time (I : Set ℝ) (u : ℝ → E) (k : ℕ) :
    orderedDerivativeWithin I (List.replicate k (1:ℝ)) u = iteratedDerivWithin k u I := by
  induction k with
  | zero => simp only [List.replicate_zero,orderedDerivativeWithin,iteratedDerivWithin_zero]
  | succ k ih =>
    funext t
    rw [List.replicate_succ,orderedDerivativeWithin,ih,iteratedDerivWithin_succ]
    rfl

namespace Ray

theorem profileSlabTimeSlice_orderedSpatialWord {T : ℝ} (hT : 0 < T)
    (F : ℝ × D → E) (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set D)))
    (l : List D) (k : ℕ) (t : Icc (0:ℝ) T) :
    let G (z : ℝ × D) := orderedDerivative l (fun y => F (z.1,y)) z.2
    ContDiffOn ℝ ∞ G (Icc 0 T ×ˢ (univ : Set D)) ∧
      profileSlabTimeSlice T G k t = orderedDerivative l (profileSlabTimeSlice T F k t) := by
  induction l with
  | nil => exact ⟨hF,rfl⟩
  | cons d l ih =>
    let U (z : ℝ × D) := orderedDerivative l (fun y => F (z.1,y)) z.2
    obtain ⟨hU,hTime⟩ := ih
    obtain ⟨hG,hD⟩ := profileSlabTimeSlice_directional hT d (u := U) hU k t
    refine ⟨hG,?_⟩
    change profileSlabTimeSlice T (fun z => directional d (fun y => U (z.1,y)) z.2) k t =
      directional d (orderedDerivative l (profileSlabTimeSlice T F k t))
    exact hD.trans (congrArg (directional d) hTime)

theorem profileSlabTimeSlice_eq_closedOrderedWord {T : ℝ} (hT : 0 < T)
    {F : ℝ × D → E} (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set D)))
    (l : List D) (k : ℕ) (t : Icc (0:ℝ) T) (y : D) :
    orderedDerivative l (profileSlabTimeSlice T F k t) y =
      orderedDerivativeWithin (Icc 0 T ×ˢ (univ : Set D))
        ((l.map fun d => (0,d))++List.replicate k ((1,0):ℝ × D)) F (t,y) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set D)
  let time := inl ℝ ℝ D
  let space := inr ℝ ℝ D
  let U := orderedDerivativeWithin S (List.replicate k ((1,0):ℝ × D)) F
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hTime (x : D) : U (t,x) = profileSlabTimeSlice T F k t x := by
    have hMap : MapsTo (fun r : ℝ => time r+(0,x)) I S := fun r hr => by
      simpa only [time,inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        (show (r,x) ∈ S from ⟨hr,mem_univ x⟩)
    have h := orderedDerivativeWithin_affine_pullback hI hS time (0,x) hMap hF (List.replicate k 1) t.property
    simp only [List.map_replicate,time,inl_apply,Prod.mk_add_mk,add_zero,zero_add] at h
    rw [orderedDerivativeWithin_real_time] at h
    exact h.symm
  rw [orderedDerivativeWithin_append_aux]
  change orderedDerivative l (profileSlabTimeSlice T F k t) y =
    orderedDerivativeWithin S (l.map fun d => (0,d)) U (t,y)
  have hMap : MapsTo (fun x : D => space x+((t:ℝ),0)) univ S := fun x _ => by
    simpa only [space,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
  have h := orderedDerivativeWithin_affine_pullback uniqueDiffOn_univ hS space ((t:ℝ),0) hMap
    (orderedDerivativeWithin_contDiffOn hS hF (List.replicate k ((1,0):ℝ × D))) l (mem_univ y)
  have he := orderedDerivativeWithin_eqOn_open (s := (univ : Set D)) isOpen_univ Subset.rfl l
    (fun x => U (t,x)) (mem_univ y)
  rw [← funext hTime,← he]
  simpa only [space,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h

end Ray

end ChaplyginBlowup
