import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.TimeSobolevTrace

/-! Arbitrary directional words of the acoustic fields are finite
linear combinations of the actual continuous Cartesian paths.
Taking a time derivative preserves this same combination. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

/-- The Cartesian expansion is made in the uniform spatial norm. -/
def soundOrderedBoundedJet (Z : List (Fin 3) → Cᵇ) (l : List Space) : Cᵇ :=
  ∑ w : Fin l.length → Fin 3, (∏ j : Fin l.length, l.get j (w j)) • Z (List.ofFn w)

theorem soundOrderedBoundedJet_apply (Z : List (Fin 3) → Cᵇ)
    (hZ : ∀ l x, HasFDerivAt (Z l : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) x)) x) (l : List Space) (x : Space) :
    soundOrderedBoundedJet Z l x = orderedDerivative l (Z [] : Space → AcousticFibre) x := by
  have hC := soundSpatialJets_contDiff (fun j y => Z j y) hZ []
  have he : iteratedFDeriv ℝ l.length (Z [] : Space → AcousticFibre) x l.get =
      orderedDerivative l (Z [] : Space → AcousticFibre) x := by
    rw [iteratedFDeriv_apply_directionWord _ _ hC,List.ofFn_get]
  rw [← he,tensor_apply_sum_coordinateWord]
  let ev : Cᵇ →L[ℝ] AcousticFibre := BoundedContinuousFunction.evalCLM ℝ x
  change ev (soundOrderedBoundedJet Z l) = _
  simp only [soundOrderedBoundedJet,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro w _
  rw [iteratedFDeriv_apply_coordinateWord _ _ hC,← soundSpatialJets_eq_orderedDerivative _ hZ]
  rfl

theorem continuous_soundOrderedBoundedJet {I : Type*} [TopologicalSpace I]
    (Z : List (Fin 3) → I → Cᵇ) (hZ : ∀ l, Continuous (Z l)) (l : List Space) :
    Continuous (fun t => soundOrderedBoundedJet (fun j => Z j t) l) := by
  unfold soundOrderedBoundedJet
  apply continuous_finsetSum
  intro w _
  let a : ℝ := ∏ j : Fin l.length, l.get j (w j)
  change Continuous (a • Z (List.ofFn w))
  exact (hZ (List.ofFn w)).const_smul a

theorem hasDerivWithinAt_soundOrderedBoundedJet {T : ℝ} (hT : 0 ≤ T)
    (Z : List (Fin 3) → Trace T Cᵇ) (D : List (Fin 3) → Icc (0:ℝ) T → Cᵇ)
    (hD : ∀ j (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (Z j)) (D j t) (Icc 0 T) t)
    (l : List Space) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => soundOrderedBoundedJet (fun j => Z j (projIcc 0 T hT s)) l)
      (soundOrderedBoundedJet (fun j => D j t) l) (Icc 0 T) t := by
  unfold soundOrderedBoundedJet
  apply HasDerivWithinAt.fun_sum
  intro w _
  let a : ℝ := ∏ j : Fin l.length, l.get j (w j)
  change HasDerivWithinAt (a • traceExtension hT (Z (List.ofFn w)))
    (a • D (List.ofFn w) t) (Icc 0 T) t
  exact (hD (List.ofFn w) t).const_smul a

end ChaplyginBlowup.Acoustic
