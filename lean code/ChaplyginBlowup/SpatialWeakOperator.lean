import ChaplyginBlowup.SpatialCoefficientDifferentiation
import ChaplyginBlowup.SpatialDifferenceDerivative

/-! Weak differentiation of a genuine operator action with a strong commutator limit. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 3500000 in
theorem IsSpatialWeakDerivative.operator_of_commutator
    (P Q : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    {e : Space} {u v : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u v)
    (hCommLim : Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) P u)
      atTop (𝓝 (Q u))) : IsSpatialWeakDerivative e (P u) (P v + Q u) := by
  intro φ
  let φ₀ := spatialTestL2 φ
  have h₁ := tendsto_inner_spatialDifference_of_weakDerivative e u v hu (norm_nonneg _)
    (fun h _ => spatialDifference_norm_le_of_weakDerivative e u v hu h) (P.adjoint φ₀)
  simp only [ContinuousLinearMap.adjoint_inner_right] at h₁
  have h₂ : Tendsto (fun n => ⟪spatialDifferenceCommutator e (differenceStep n) P u,φ₀⟫)
      atTop (𝓝 ⟪Q u,φ₀⟫) :=
    ((show Continuous (fun w : HilbertSpatialL2 K => ⟪w,φ₀⟫) from continuous_id.inner continuous_const).tendsto
      (Q u)).comp hCommLim
  have hVal := h₁.add h₂
  simp only [← inner_add_left,spatialDifferenceCommutator,add_sub_cancel] at hVal
  exact tendsto_nhds_unique hVal (spatialDifference_pairing_tendsto e (P u) φ)

end ChaplyginBlowup
