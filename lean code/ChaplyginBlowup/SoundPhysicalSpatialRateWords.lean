import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The time rate in the physical sound equation determines the rates of
all spatial words using spatial derivatives alone. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
theorem orderedDerivative_soundPhysicalRate {U R : Space → AcousticFibre}
    (hU : ContDiff ℝ ∞ U)
    (hR : ∀ x, R x = ∑ i : Fin 3,
      soundPrincipal (axis i) (soundRest + U x) (directional (axis i) U x))
    (l : List (Fin 3)) (x : Space) :
    orderedDerivative (l.map axis) R x =
      soundPhysicalRHS l (fun j => orderedDerivative (j.map axis) U x) := by
  let A (i : Fin 3) (y : Space) := soundPrincipal (axis i) (soundRest + U y)
  let B (i : Fin 3) := directional (axis i) U
  let J (j : List (Fin 3)) := orderedDerivative (j.map axis) U x
  have hA (i : Fin 3) : ContDiffOn ℝ ∞ (A i) univ :=
    (soundPrincipal (axis i)).contDiff.comp_contDiffOn (contDiffOn_const.add hU.contDiffOn)
  have hB (i : Fin 3) : ContDiffOn ℝ ∞ (B i) univ :=
    directional_contDiffOn isOpen_univ _ hU.contDiffOn
  have hCoef (i : Fin 3) (j : List (Fin 3)) :
      orderedDerivative (j.map axis) (A i) x =
        soundPrincipal (axis i) ((if j = [] then soundRest else 0) + J j) := by
    cases j with
    | nil => rfl
    | cons e j =>
      change orderedDerivative ((e :: j).map axis)
        (soundPrincipal (axis i) ∘ fun y => soundRest + U y) x = _
      have hConst : ContDiffOn ℝ ∞ (fun _ : Space => soundRest) univ := contDiffOn_const
      rw [orderedDerivative_map isOpen_univ _ _ (hConst.add hU.contDiffOn) (mem_univ x)]
      change soundPrincipal (axis i)
        (orderedDerivative ((e :: j).map axis) (fun y => soundRest + U y) x) = _
      rw [orderedDerivative_add isOpen_univ _ hConst hU.contDiffOn (mem_univ x),
        orderedDerivative_const_nonempty soundRest ((e :: j).map axis) (by simp)]
      simp only [Pi.zero_apply, List.cons_ne_nil, if_false, J]
  have hJet (i : Fin 3) (j : List (Fin 3)) :
      orderedDerivative (j.map axis) (B i) x = J (j ++ [i]) := by
    simp only [J, List.map_append, List.map_cons, List.map_nil, orderedDerivative_append_eq, B]
    rfl
  have hOne (i : Fin 3) :
      orderedDerivative (l.map axis) (fun y => A i y (B i y)) x =
        soundPhysicalDirection i l J := by
    have hSum := orderedCommutator_eq_sum isOpen_univ (l.map axis) (hA i) (hB i) (mem_univ x)
    change orderedCommutator (l.map axis) (A i) (B i) x =
      ((commutatorPartitions (l.map axis)).map _).sum at hSum
    rw [commutatorPartitions_map, List.map_map] at hSum
    calc
      _ = A i x (orderedDerivative (l.map axis) (B i) x) +
          orderedCommutator (l.map axis) (A i) (B i) x := by
        unfold orderedCommutator
        abel
      _ = _ := by
        rw [hSum, hJet, soundPhysicalDirection]
        change soundJetProduct i [] l J + ((commutatorPartitions l).map _).sum = _
        congr 1
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_def, hCoef, hJet, soundJetProduct]
  change orderedDerivative (l.map axis) R x = ∑ i : Fin 3, soundPhysicalDirection i l J
  rw [show R = fun y => ∑ i : Fin 3, A i y (B i y) from funext hR,
    orderedDerivative_finset_sum isOpen_univ _ Finset.univ (fun i y => A i y (B i y))
      (fun i _ => (hA i).clm_apply (hB i)) (mem_univ x)]
  exact Finset.sum_congr rfl fun i _ => hOne i

end ChaplyginBlowup.Acoustic
