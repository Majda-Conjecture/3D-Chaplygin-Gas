import ChaplyginBlowup.SeedClosedTimeRepresentativesFromState
import ChaplyginBlowup.SeedWeightedSpatialJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The state part of eq:round7-exact-seed-class, read as derivatives of
the exact physical velocity and sound-speed perturbations. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem WeightedSeedStateClass.physical_state_time_jets {T a R B : ℝ} {f : Flow}
    (hT : 0 < T) (state : WeightedSeedStateClass f T a R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ B ∧
      ∀ (i : Fin 3) (t : I), WeightedSpatialJets a R A r H
        (fun x => iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I (t:ℝ)) := by
  intro I
  obtain ⟨ζ,H,r,A,_,rates,_,ids,hH,hr,hA,cost,size⟩ := state.closed_time_representatives hT smooth
  let J (i : Fin 3) (t : ℝ) (x : Space) :=
    iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I t
  have initial (t : I) (x : Space) : J 0 t x = ζ 0 t x := (ids t x).1.symm
  have step (i : Fin 2) (prev : ∀ (t : I) x, J i.castSucc t x = ζ i.castSucc t x) :
      ∀ (t : I) x, J i.succ t x = ζ i.succ t x := by
    intro t x
    have read : HasDerivWithinAt (fun s => J i.castSucc s x) (ζ i.succ t x) I (t:ℝ) :=
      (rates i t x).hasDerivWithinAt.congr_of_mem (fun s hs => prev ⟨s,hs⟩ x) t.property
    change iteratedDerivWithin (i.val+1) (fun s => flowSoundField f (s,x)) I (t:ℝ) = _
    rw [iteratedDerivWithin_succ]
    exact read.derivWithin (uniqueDiffOn_Icc hT t t.property)
  have first : ∀ (t : I) x, J 1 t x = ζ 1 t x := step 0 initial
  have second : ∀ (t : I) x, J 2 t x = ζ 2 t x := step 1 first
  have same (i : Fin 3) (t : I) : J i t = ζ i t := by
    fin_cases i
    · exact funext (initial t)
    · exact funext (first t)
    · exact funext (second t)
  refine ⟨H,r,A,hH,hr,hA,cost,fun i t => ?_⟩
  change WeightedSpatialJets a R A r H (J i t)
  rw [same]
  intro m
  simpa only [weight,mul_assoc] using size i m t

end ChaplyginBlowup.Seed
