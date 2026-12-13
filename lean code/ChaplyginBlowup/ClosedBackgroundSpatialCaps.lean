import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! Qualitative global coefficient bounds for a background extended by
clamping time to a compact interval containing the physical slab. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

/-- Uniform caps on a compact interval use the actual bounded spatial words,
including the three Cartesian first derivatives. -/
theorem exists_compact_time_spatial_caps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : List Space → ℝ → Space →ᵇ E)
    (hc : ∀ l, Continuous (F l))
    (hword : ∀ l t, (F l t : Space → E) = orderedDerivative l (F [] t : Space → E))
    (a b : ℝ) :
    ∃ C K : ℝ≥0, ∀ t ∈ Icc a b, ∀ x : Space,
      ‖F [] t x‖ ≤ C ∧ ‖fderiv ℝ (F [] t : Space → E) x‖ ≤ K := by
  let I := Icc a b
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let A (l : List Space) : ContinuousMap I (Space →ᵇ E) := ⟨fun t => F l t,(hc l).comp continuous_subtype_val⟩
  refine ⟨‖A []‖₊,∑ i : Fin 3, ‖A [axis i]‖₊,?_⟩
  intro t ht x
  let s : I := ⟨t,ht⟩
  have hBound (l : List Space) : ‖F l t x‖ ≤ ‖A l‖ :=
    ((F l t).norm_coe_le_norm x).trans ((A l).norm_coe_le_norm s)
  refine ⟨hBound [],(opNorm_le_sum_axis _).trans ?_⟩
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : F [axis i] t x = fderiv ℝ (F [] t : Space → E) x (axis i) :=
    congrFun (hword [axis i] t) x
  rw [← he]
  exact hBound [axis i]

end ChaplyginBlowup.Acoustic
