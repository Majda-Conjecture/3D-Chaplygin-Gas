import ChaplyginBlowup.MomentumTime
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Recover physical time derivatives from the unnormalized label
equation on the same particle path, including the one-sided endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 15500000 in
theorem profile_timeRates_of_inverseFlow {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space)
    (u rate : ℝ × (Space × ℝ) → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set (Space × ℝ))
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) y θ, HasDerivWithinAt (fun s => u (s,(y,θ))) (rate (t,(y,θ))) I (t:ℝ)) →
    let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
    let R (z : ℝ × (Space × ℝ)) := rate (z.1,(Y (z.1,z.2.1),z.2.2)) -
      fderiv ℝ (fun x => U (z.1,x)) z.2 (v (z.1,z.2.1),0)
    ContDiffOn ℝ ∞ U S ∧
      (∀ (t : I) x θ, HasDerivWithinAt (fun s => U (s,(x,θ))) (R (t,(x,θ))) I (t:ℝ)) ∧
      ∀ m x θ, EqOn (iteratedDerivWithin (m+1) (fun s => U (s,(x,θ))) I)
        (iteratedDerivWithin m (fun s => R (s,(x,θ))) I) I := by
  intro I S hu hY hPath hYX hXY hRate U R
  let yv (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  let lift (z : ℝ × (Space × ℝ)) : ℝ × (Space × ℝ) := (z.1,(Y (yv z),z.2.2))
  have hyv : ContDiff ℝ ∞ yv := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hLift : ContDiffOn ℝ ∞ lift S := contDiff_fst.contDiffOn.prodMk
    ((hY.comp hyv.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hU : ContDiffOn ℝ ∞ U S := hu.comp hLift (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hTime (t : I) (x : Space) (θ : ℝ) : HasDerivWithinAt (fun s => U (s,(x,θ))) (R (t,(x,θ))) I (t:ℝ) := by
    let z : ℝ × (Space × ℝ) := (t,(x,θ))
    let y := Y (t,x)
    let P (s : ℝ) : ℝ × (Space × ℝ) := (s,(X (s,y),θ))
    let Q (s : ℝ) : ℝ × (Space × ℝ) := (s,(x,θ))
    let D := fderivWithin ℝ U S z
    let d : Space × ℝ := (v (t,x),0)
    have hz : z ∈ S := ⟨t.property,mem_univ _⟩
    have hPz : P t = z := by
      change ((t:ℝ),(X (t,Y (t,x)),θ)) = ((t:ℝ),(x,θ))
      rw [hXY t x]
    have hD : HasFDerivWithinAt U D S z := ((hU.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    have hP : HasDerivWithinAt P (1,d) I (t:ℝ) := by
      have hp := (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk ((hPath t y).prodMk (hasDerivWithinAt_const _ _ θ))
      change HasDerivWithinAt P (1,(v (t,X (t,y)),0)) I (t:ℝ) at hp
      rw [hXY t x] at hp
      exact hp
    have hQ : HasDerivWithinAt Q (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ (x,θ))
    have hPComp : HasDerivWithinAt (U ∘ P) (D (1,d)) I (t:ℝ) :=
      (show HasFDerivWithinAt U D S (P t) by rwa [hPz]).comp_hasDerivWithinAt (t:ℝ) hP
        (fun _ hs => ⟨hs,mem_univ _⟩)
    have hEq (s : ℝ) (hs : s ∈ I) : (U ∘ P) s = u (s,(y,θ)) := by
      change u (s,(Y (s,X (s,y)),θ)) = _
      rw [hYX ⟨s,hs⟩ y]
    have hAlong : HasDerivWithinAt (U ∘ P) (rate (t,(y,θ))) I (t:ℝ) :=
      (hRate t y θ).congr hEq (hEq t t.property)
    have hUnique := uniqueDiffOn_Icc hT t t.property
    have hVal : D (1,d) = rate (t,(y,θ)) := (hPComp.derivWithin hUnique).symm.trans (hAlong.derivWithin hUnique)
    have hAff : HasFDerivWithinAt (fun q : Space × ℝ => ((t:ℝ),q)) (inr ℝ ℝ (Space × ℝ)) univ (x,θ) :=
      (hasFDerivAt_prodMk_right (t:ℝ) (x,θ)).hasFDerivWithinAt
    have hSpatial : HasFDerivAt (fun q : Space × ℝ => U (t,q)) (D.comp (inr ℝ ℝ (Space × ℝ))) (x,θ) :=
      hasFDerivWithinAt_univ.mp (hD.comp (x,θ) hAff (fun _ _ => ⟨t.property,mem_univ _⟩))
    have hSplit : D (1,0)+fderiv ℝ (fun q => U (t,q)) (x,θ) d = D (1,d) := by
      rw [hSpatial.fderiv,comp_apply,← map_add]
      congr 1
      simp
    have hQMap : MapsTo Q I S := fun _ hs => ⟨hs,mem_univ _⟩
    have h := (show HasFDerivWithinAt U D S (Q t) from hD).comp_hasDerivWithinAt (t:ℝ) hQ hQMap
    exact h.congr_deriv (eq_sub_of_add_eq (hSplit.trans hVal))
  refine ⟨hU,hTime,fun m x θ t ht => ?_⟩
  have hDeriv : EqOn (derivWithin (fun s => U (s,(x,θ))) I) (fun s => R (s,(x,θ))) I := fun s hs =>
    (hTime ⟨s,hs⟩ x θ).derivWithin (uniqueDiffOn_Icc hT s hs)
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr hDeriv ht

end ChaplyginBlowup.Ray
