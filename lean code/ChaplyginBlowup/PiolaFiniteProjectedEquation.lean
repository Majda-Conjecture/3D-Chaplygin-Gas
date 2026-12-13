import ChaplyginBlowup.PiolaFiniteSpatialRegularity
import ChaplyginBlowup.PiolaCommutatorCoefficientBounds

/-! The actual two-source equation with finite-order coefficients.
Both spatial commutators are formed before the backward time integral,
so the original projected integral bound is retained. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

theorem piolaSpatialProductOperator_commutator_eq {T : ℝ} (hT : 0 ≤ T)
    (G D : List Space → SpaceTime → Space →L[ℝ] Space) (u : List Space → spaceFirstL2 T)
    (l : List Space) :
    let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
    spatialProductCommutator (piolaSpatialProductOperator hT G D) u l =
      spatialProductCommutator (fun j => piolaSlabProduct (G j)) u l+
        I (spatialProductCommutator (fun j => piolaSlabProduct (D j)) u l) := by
  intro I
  let P (p : List Space × List Space) := piolaSlabProduct (G p.1) (u p.2)
  let Q (p : List Space × List Space) := piolaSlabProduct (D p.1) (u p.2)
  have join (s : List (List Space × List Space)) :
      (s.map (fun p => P p+I (Q p))).sum = (s.map P).sum+I (s.map Q).sum := by
    induction s with
    | nil => simp
    | cons p s ih =>
      simp only [List.map_cons,List.sum_cons,ih,map_add]
      abel
  exact join (commutatorPartitions l)

theorem piolaProjectedLocalProductDerivative_le {T κ : ℝ} (hT : 0 < T)
    (G D : List Space → SpaceTime → Space →L[ℝ] Space)
    (u : List Space → spaceFirstL2 T) (l : List Space) (a b : spaceFirstL2 T) :
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    let Cg := spatialProductCommutator (fun j => piolaSlabProduct (G j)) u l
    let Cd := spatialProductCommutator (fun j => piolaSlabProduct (D j)) u l
    κ*‖u l‖ ≤ ‖W.starProjection
      (a+I b-spatialProductCommutator (piolaSpatialProductOperator hT.le G D) u l)‖ →
    κ*‖u l‖ ≤ ‖a-Cg‖+(T/Real.pi)*‖b-Cd‖ := by
  intro I W Cg Cd h
  rw [piolaSpatialProductOperator_commutator_eq hT.le G D u l] at h
  have hSplit : a+I b-(Cg+I Cd) = (a-Cg)+I (b-Cd) := by
    rw [map_sub]
    abel
  change κ*‖u l‖ ≤ ‖W.starProjection (a+I b-(Cg+I Cd))‖ at h
  rw [hSplit,map_add] at h
  exact (h.trans (norm_add_le _ _)).trans (add_le_add (W.norm_starProjection_apply_le _)
    (norm_slabPiolaProjection_backwardIntegral_le hT _))

end ChaplyginBlowup.Acoustic
