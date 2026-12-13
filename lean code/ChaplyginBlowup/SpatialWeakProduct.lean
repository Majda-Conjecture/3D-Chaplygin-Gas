import ChaplyginBlowup.SpatialWeakOperator

/-! Weak differentiation and the genuine bounded operator-valued product. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem IsSpatialWeakDerivative.sub {e : Space} {u v u' v' : HilbertSpatialL2 K}
    (hu : IsSpatialWeakDerivative e u u') (hv : IsSpatialWeakDerivative e v v') :
    IsSpatialWeakDerivative e (u - v) (u' - v') := by
  intro φ
  rw [inner_sub_left,hu φ,hv φ,inner_sub_left]
  ring

omit [CompleteSpace K] in
theorem IsSpatialWeakDerivative.add {e : Space} {u v u' v' : HilbertSpatialL2 K}
    (hu : IsSpatialWeakDerivative e u u') (hv : IsSpatialWeakDerivative e v v') :
    IsSpatialWeakDerivative e (u + v) (u' + v') := by
  intro φ
  rw [inner_add_left,hu φ,hv φ,inner_add_left]
  ring

set_option maxHeartbeats 3500000 in
/-- The weak derivative of multiplication by a genuine differentiable operator field. -/
theorem IsSpatialWeakDerivative.coefficient {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hC : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hBd : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    {e : Space} {u v : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialCoefficientL2 hA u)
      (spatialCoefficientL2 hA v +
        spatialCoefficientL2 (memLp_spatialCoefficientDerivative hC hBd e) u) := by
  exact IsSpatialWeakDerivative.operator_of_commutator (spatialCoefficientL2 hA)
    (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hC hBd e)) hu
    (spatialDifferenceCommutator_tendsto hA hC hD hBd e u)

end ChaplyginBlowup
