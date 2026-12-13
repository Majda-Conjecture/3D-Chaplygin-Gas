import ChaplyginBlowup.SeedClosedAngularParameterJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Closed-slab word calculus used by the longitudinal recursion.
These proofs are from Lu's angular jets and moving-label developments. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

theorem orderedDerivativeWithin_eventuallyEq {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set D} {z : D} {u v : D → E}
    (near : u =ᶠ[𝓝[s] z] v) (l : List D) :
    orderedDerivativeWithin s l u =ᶠ[𝓝[s] z] orderedDerivativeWithin s l v := by
  induction l with
  | nil => exact near
  | cons d l ih =>
    exact (ih.fderivWithin (𝕜 := ℝ)).mono (fun x h => congrArg (fun a : D →L[ℝ] E => a d) h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedProfile_angleJet_eq_iteratedDeriv {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {U : SpaceTime × ℝ → E} (hU : ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)))
    (j : ℕ) {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) :
    orderedDerivativeWithin (S ×ˢ (univ : Set ℝ))
      (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,θ) =
      iteratedDeriv j (fun s => U (z,s)) θ := by
  let Ω := S ×ˢ (univ : Set ℝ)
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    let H := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U
    have hH := (orderedDerivativeWithin_contDiffOn (hS.prod uniqueDiffOn_univ) hU
      (List.replicate j ((0,1):SpaceTime × ℝ))).differentiableOn (by simp)
    have hd := ((hH (z,θ) ⟨hz,mem_univ θ⟩).hasFDerivWithinAt.comp_hasFDerivAt θ
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z θ)
      (Eventually.of_forall fun s => ⟨hz,mem_univ s⟩)).hasDerivAt.deriv
    rw [List.replicate_succ,iteratedDeriv_succ,← funext ih]
    exact hd.symm

theorem closedProfile_angleJet_multiplier {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set SpaceTime} (hs : UniqueDiffOn ℝ S)
    {A : SpaceTime → E →L[ℝ] F} {U : SpaceTime × ℝ → E}
    (sA : ContDiffOn ℝ ∞ A S) (sU : ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)))
    (j : ℕ) {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) :
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    orderedDerivativeWithin Ω α (fun e => A e.1 (U e)) (z,θ) =
      A z (orderedDerivativeWithin Ω α U (z,θ)) := by
  intro Ω α
  have joint : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => A e.1 (U e)) Ω :=
    (sA.comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sU
  have fixed := (A z).contDiff.comp_contDiffOn sU
  calc
    _ = iteratedDeriv j (fun β => A z (U (z,β))) θ :=
      closedProfile_angleJet_eq_iteratedDeriv hs joint j hz θ
    _ = orderedDerivativeWithin Ω α ((A z) ∘ U) (z,θ) :=
      (closedProfile_angleJet_eq_iteratedDeriv hs fixed j hz θ).symm
    _ = _ := orderedDerivativeWithin_map (hs.prod uniqueDiffOn_univ) sU (A z) α ⟨hz,mem_univ θ⟩

end ChaplyginBlowup.Acoustic
