import ChaplyginBlowup.SpatialGradientAssembly
import ChaplyginBlowup.OrdinarySource

/-! An actual L² gradient has commuting mixed weak partial derivatives. -/

noncomputable section

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic Helmholtz Newtonian TimeSobolev VectorPotential

theorem spatialAxisInsert_inner (i : Fin 3) (a : HilbertSpatialL2 ℝ) (q : SpatialL2) :
    ⟪spatialAxisInsert i a,q⟫ = ⟪a,spatialComponent i q⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialAxisInsert_ae i a,spatialComponent_ae i q] with x h₁ h₂
  rw [h₁,h₂,real_inner_smul_left,real_inner_comm (q x) (axis i),inner_axis,Real.inner_apply]

theorem spatialComponent_inner_test (i : Fin 3) (q : SpatialL2) (φ : ScalarTest) :
    ⟪spatialComponent i q,spatialTestL2 φ⟫ = ∫ x, ⟪q x,axis i⟫ * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialComponent_ae i q,spatialTestL2_ae φ] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply,inner_axis]

private theorem coordinateTest_swap (φ : ScalarTest) (i j : Fin 3) :
    coordinateTest (coordinateTest φ i) j = coordinateTest (coordinateTest φ j) i := by
  have hfinite (n : ℕ) : ContDiff ℝ n (φ : Space → ℝ) := φ.contDiff.of_le (mod_cast le_top)
  exact DFunLike.ext _ _ (partialDerivative_comm φ (hfinite 2) i j)

set_option maxHeartbeats 1800000 in
theorem gradientSpace_weakDerivative_coordinates_eq {q : SpatialL2}
    (hq : q ∈ gradientSpace (volume : Measure Space)) {dq : Fin 3 → SpatialL2}
    (hdq : ∀ j, IsSpatialWeakDerivative (axis j) q (dq j)) (i j : Fin 3) :
    spatialComponent i (dq j) = spatialComponent j (dq i) := by
  let a := Helmholtz.potentialOf (⟨q,hq⟩ : gradientSpace (volume : Measure Space))
  have ha : (a,q) ∈ homogeneousSpace (volume : Measure Space) := potentialOf_mem ⟨q,hq⟩
  have hvol : (volume : Measure Space) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have hPotential (k : Fin 3) (ψ : ScalarTest) :
      (∫ x, a x * coordinateTest ψ k x) = -⟪spatialComponent k q,spatialTestL2 ψ⟫ := by
    rw [spatialComponent_inner_test]
    exact weak_gradient hvol ha ψ (axis k)
  have hi : IsSpatialWeakDerivative (axis j) (spatialComponent i q) (spatialComponent i (dq j)) :=
    (hdq j).compLpL (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hj : IsSpatialWeakDerivative (axis i) (spatialComponent j q) (spatialComponent j (dq i)) :=
    (hdq i).compLpL (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_spatialTestL2 (K := ℝ)).induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro φ
  change ⟪spatialComponent i (dq j),spatialTestL2 φ⟫ =
    ⟪spatialComponent j (dq i),spatialTestL2 φ⟫
  rw [hi φ,hj φ,spatialTest_lineDeriv_axis_eq,spatialTest_lineDeriv_axis_eq]
  have hp := hPotential i (coordinateTest φ j)
  rw [coordinateTest_swap φ j i] at hp
  exact hp.symm.trans (hPotential j (coordinateTest φ i))

end ChaplyginBlowup
