import ChaplyginBlowup.HilbertOperatorEntries
import ChaplyginBlowup.Equation

/-! Write a physical coefficient matrix in a Euclidean Hilbert space
before applying the weak Sobolev product estimate. The actual action
on a vector and all spatial coefficient derivatives are unchanged. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

abbrev SpatialMatrixEntries := EuclideanSpace ℝ (Fin 3 × Fin 3)

abbrev spatialOperatorEntries : (Space →L[ℝ] Space) →L[ℝ] SpatialMatrixEntries :=
  hilbertOperatorEntries (EuclideanSpace.basisFun (Fin 3) ℝ)

@[simp] theorem spatialOperatorEntries_apply (C : Space →L[ℝ] Space) (ij : Fin 3 × Fin 3) :
    spatialOperatorEntries C ij = C (axis ij.2) ij.1 := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis] using
    hilbertOperatorEntries_apply (EuclideanSpace.basisFun (Fin 3) ℝ) C ij

abbrev spatialMatrixAction : SpatialMatrixEntries →L[ℝ] (Space →L[ℝ] Space) :=
  hilbertMatrixAction (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem spatialMatrixAction_entries_apply (C : Space →L[ℝ] Space) (x : Space) :
    spatialMatrixAction (spatialOperatorEntries C) x = C x :=
  hilbertMatrixAction_entries_apply (EuclideanSpace.basisFun (Fin 3) ℝ) C x

theorem orderedDerivative_operatorEntries_on {O : Set Space} (hO : IsOpen O) (l : List Space)
    {C : Space → Space →L[ℝ] Space} (hC : ContDiffOn ℝ ∞ C O) :
    EqOn (orderedDerivative l (spatialOperatorEntries ∘ C))
      (spatialOperatorEntries ∘ orderedDerivative l C) O :=
  orderedDerivative_hilbertOperatorEntries_on (EuclideanSpace.basisFun (Fin 3) ℝ) hO l hC

end ChaplyginBlowup
