import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.CylindricalJets

/-! Identify the same mixed word in the closed cylinder and in the
finite time-slice estimates. The spatial directions follow the time
derivative, also when the time derivative is one-sided. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem orderedDerivativeWithin_append_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (l k : List X) (f : X → E) :
    orderedDerivativeWithin S (l++k) f =
      orderedDerivativeWithin S l (orderedDerivativeWithin S k f) := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append,orderedDerivativeWithin,ih]

set_option maxHeartbeats 8500000 in
theorem orderedDerivativeWithin_timeWord_eq_slice {T : ℝ} (hT : 0 < T)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)))
    (j : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    orderedDerivativeWithin (Icc 0 T ×ˢ (univ : Set Space)) (List.replicate j (1,0)) u (t,x) =
      profileSlabTimeSlice T u j t x := by
  induction j generalizing t with
  | zero => simp only [List.replicate_zero,orderedDerivativeWithin,profileSlabTimeSlice,iteratedDerivWithin_zero]
  | succ j ih =>
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let V := orderedDerivativeWithin S (List.replicate j (1,0)) u
    have hU := uniqueDiffOn_Icc hT
    have hV : ContDiffOn ℝ ∞ V S := orderedDerivativeWithin_contDiffOn (hU.prod uniqueDiffOn_univ) hu _
    have hDiff := (hV.differentiableOn (by simp) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    have hPath : HasDerivAt (fun s : ℝ => (s,x)) ((1,0):SpaceTime) t :=
      (hasDerivAt_id (t:ℝ)).prodMk (hasDerivAt_const (t:ℝ) x)
    have hMap : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
    have hD : derivWithin (fun s => V (s,x)) I t = fderivWithin ℝ V S (t,x) (1,0) :=
      (hDiff.comp_hasDerivWithinAt (t:ℝ) hPath.hasDerivWithinAt hMap).derivWithin (hU t t.property)
    have he : EqOn (fun s => V (s,x)) (iteratedDerivWithin j (fun s => u (s,x)) I) I :=
      fun s hs => ih ⟨s,hs⟩
    rw [List.replicate_succ]
    change fderivWithin ℝ V S (t,x) (1,0) = iteratedDerivWithin (j+1) (fun s => u (s,x)) I t
    rw [iteratedDerivWithin_succ,← hD]
    exact derivWithin_congr he (he t.property)

set_option maxHeartbeats 6500000 in
theorem orderedDerivativeWithin_mixedWord_eq_slice {T : ℝ} (hT : 0 < T)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)))
    (l : List Space) (j : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    orderedDerivativeWithin (Icc 0 T ×ˢ (univ : Set Space))
      ((l.map fun e => (0,e))++List.replicate j (1,0)) u (t,x) =
      orderedDerivative l (profileSlabTimeSlice T u j t) x := by
  rw [orderedDerivativeWithin_append_eq]
  have hU := uniqueDiffOn_Icc hT
  have hJ := orderedDerivativeWithin_contDiffOn (hU.prod uniqueDiffOn_univ) hu (List.replicate j (1,0))
  rw [orderedDerivativeWithin_spaceSlice hU hJ t.property l x]
  exact congrArg (fun f => orderedDerivative l f x)
    (funext fun y => orderedDerivativeWithin_timeWord_eq_slice hT hu j t y)

end ChaplyginBlowup.Ray
