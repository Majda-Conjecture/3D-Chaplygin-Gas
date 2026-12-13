import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.MomentumTime

/-! Spatial derivatives on a time cylinder are the actual derivatives
of each spatial slice, including at the initial time. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup

open Acoustic

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedDerivativeWithin (s : Set X) : List X → (X → E) → X → E
  | [], u => u
  | d :: ds, u => fun z => fderivWithin ℝ (orderedDerivativeWithin s ds u) s z d

theorem orderedDerivativeWithin_contDiffOn {s : Set X} (hs : UniqueDiffOn ℝ s)
    {u : X → E} (hu : ContDiffOn ℝ ∞ u s) (ds : List X) :
    ContDiffOn ℝ ∞ (orderedDerivativeWithin s ds u) s := by
  induction ds with
  | nil => exact hu
  | cons d ds ih =>
    exact (ih.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem orderedDerivativeWithin_eqOn_open {s O : Set X} (hO : IsOpen O) (hSub : O ⊆ s)
    (ds : List X) (u : X → E) :
    EqOn (orderedDerivativeWithin s ds u) (orderedDerivative ds u) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro z hz
    have hNear : s ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hSub
    have hEq : orderedDerivativeWithin s ds u =ᶠ[𝓝 z] orderedDerivative ds u :=
      Filter.mem_of_superset (hO.mem_nhds hz) ih
    change fderivWithin ℝ (orderedDerivativeWithin s ds u) s z d =
      fderiv ℝ (orderedDerivative ds u) z d
    rw [fderivWithin_of_mem_nhds hNear, hEq.fderiv_eq (𝕜 := ℝ)]

set_option maxHeartbeats 5200000 in
theorem fderiv_spaceSlice {I : Set ℝ} {u : SpaceTime → E}
    (hu : DifferentiableOn ℝ u (I ×ˢ (univ : Set Space))) {t : ℝ} (ht : t ∈ I) (x : Space) :
    fderiv ℝ (fun y => u (t,y)) x =
      (fderivWithin ℝ u (I ×ˢ (univ : Set Space)) (t,x)).comp (inr ℝ ℝ Space) := by
  have hT := (hu (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  exact (hT.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    (Filter.Eventually.of_forall fun y => ⟨ht,mem_univ y⟩)).fderiv

set_option maxHeartbeats 6300000 in
theorem orderedDerivativeWithin_spaceSlice {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u (I ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ I) (ds : List Space) (x : Space) :
    orderedDerivativeWithin (I ×ˢ (univ : Set Space)) (ds.map fun e => (0,e)) u (t,x) =
      orderedDerivative ds (fun y => u (t,y)) x := by
  induction ds generalizing x with
  | nil => rfl
  | cons e ds ih =>
    let w := orderedDerivativeWithin (I ×ˢ (univ : Set Space)) (ds.map fun e => (0,e)) u
    have hw : DifferentiableOn ℝ w (I ×ˢ (univ : Set Space)) :=
      (orderedDerivativeWithin_contDiffOn (hI.prod uniqueDiffOn_univ) hu _).differentiableOn (by simp)
    change fderivWithin ℝ w _ (t,x) (0,e) = fderiv ℝ (orderedDerivative ds (fun y => u (t,y))) x e
    rw [← funext ih,fderiv_spaceSlice hw ht]
    rfl

end ChaplyginBlowup
