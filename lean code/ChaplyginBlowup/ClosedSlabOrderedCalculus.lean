import ChaplyginBlowup.CylindricalJets

/-! The ordered Leibniz formula and commutation of coordinate derivatives
extend to the endpoints of a closed time slab. The derivatives at the
endpoints are within derivatives on the same slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem orderedDerivativeWithin_congr_eqOn {s : Set X} {u v : X → E}
    (he : EqOn u v s) (l : List X) :
    EqOn (orderedDerivativeWithin s l u) (orderedDerivativeWithin s l v) s := by
  induction l with
  | nil => exact he
  | cons d l ih =>
    intro z hz
    change fderivWithin ℝ (orderedDerivativeWithin s l u) s z d =
      fderivWithin ℝ (orderedDerivativeWithin s l v) s z d
    rw [fderivWithin_congr' ih hz]

theorem orderedDerivativeWithin_map {s : Set X} (hs : UniqueDiffOn ℝ s)
    {u : X → E} (hu : ContDiffOn ℝ ∞ u s) (L : E →L[ℝ] F) (l : List X) :
    EqOn (orderedDerivativeWithin s l (L ∘ u)) (L ∘ orderedDerivativeWithin s l u) s := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons d l ih =>
    intro z hz
    have hd := ((orderedDerivativeWithin_contDiffOn hs hu l).differentiableOn (by simp) z hz)
      |>.hasFDerivWithinAt
    change fderivWithin ℝ (orderedDerivativeWithin s l (L ∘ u)) s z d =
      L (fderivWithin ℝ (orderedDerivativeWithin s l u) s z d)
    rw [fderivWithin_congr' ih hz,(L.hasFDerivAt.comp_hasFDerivWithinAt z hd).fderivWithin (hs z hz)]
    rfl

private theorem slab_interior {T : ℝ} (hT : 0 < T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    IsOpen O ∧ (O ⊆ S) ∧ S ⊆ closure O := by
  intro S O
  refine ⟨isOpen_Ioo.prod isOpen_univ,prod_mono Ioo_subset_Icc_self Subset.rfl,?_⟩
  rw [show O = Ioo (0:ℝ) T ×ˢ (univ : Set Space) from rfl,
    closure_prod_eq,closure_Ioo hT.ne,closure_univ]

set_option maxHeartbeats 5500000 in
theorem orderedDerivativeWithin_slab_clm_apply {T : ℝ} (hT : 0 < T) (l : List SpaceTime)
    {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ u S →
    EqOn (orderedDerivativeWithin S l (fun z => a z (u z))) (fun z =>
      ((derivativePartitions l).map (fun p =>
        orderedDerivativeWithin S p.1 a z (orderedDerivativeWithin S p.2 u z))).sum) S := by
  intro S ha hu
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  obtain ⟨hO,hOS,hClosure⟩ := slab_interior hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let A := orderedDerivativeWithin S l (fun z => a z (u z))
  let b (p : List SpaceTime × List SpaceTime) (z : SpaceTime) :=
    orderedDerivativeWithin S p.1 a z (orderedDerivativeWithin S p.2 u z)
  have hA : ContinuousOn A S :=
    (orderedDerivativeWithin_contDiffOn hS (ha.clm_apply hu) l).continuousOn
  have hb (p : List SpaceTime × List SpaceTime) : ContDiffOn ℝ ∞ (b p) S :=
    (orderedDerivativeWithin_contDiffOn hS ha p.1).clm_apply (orderedDerivativeWithin_contDiffOn hS hu p.2)
  apply EqOn.of_subset_closure _ hA (contDiffOn_list_sum _ b (fun p _ => hb p)).continuousOn hOS hClosure
  intro z hz
  have hL := orderedDerivativeWithin_eqOn_open hO hOS l (fun z => a z (u z)) hz
  change A z = _
  rw [show A z = _ from hL,orderedDerivative_clm_apply hO l (ha.mono hOS) (hu.mono hOS) hz]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  dsimp only [b]
  rw [orderedDerivativeWithin_eqOn_open hO hOS p.1 a hz,orderedDerivativeWithin_eqOn_open hO hOS p.2 u hz]

set_option maxHeartbeats 5500000 in
theorem orderedDerivativeWithin_slab_directional {T : ℝ} (hT : 0 < T) (l : List SpaceTime)
    (e : SpaceTime) {u : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ u S →
    EqOn (orderedDerivativeWithin S l (fun z => fderivWithin ℝ u S z e))
      (orderedDerivativeWithin S (e::l) u) S := by
  intro S hu
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  obtain ⟨hO,hOS,hClosure⟩ := slab_interior hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let A := orderedDerivativeWithin S l (orderedDerivativeWithin S [e] u)
  let B := orderedDerivativeWithin S (e::l) u
  have hA : ContDiffOn ℝ ∞ A S := orderedDerivativeWithin_contDiffOn hS
    (orderedDerivativeWithin_contDiffOn hS hu [e]) l
  have hB : ContDiffOn ℝ ∞ B S := orderedDerivativeWithin_contDiffOn hS hu (e::l)
  apply EqOn.of_subset_closure _ hA.continuousOn hB.continuousOn hOS hClosure
  intro z hz
  have hDer : EqOn (orderedDerivativeWithin S [e] u) (directional e u) O :=
    orderedDerivativeWithin_eqOn_open hO hOS [e] u
  rw [show A z = _ from orderedDerivativeWithin_eqOn_open hO hOS l _ hz,
    orderedDerivative_congr hO l hDer hz,
    orderedDerivative_directional hO l e (hu.mono hOS) hz]
  exact (orderedDerivativeWithin_eqOn_open hO hOS (e::l) u hz).symm

end ChaplyginBlowup

