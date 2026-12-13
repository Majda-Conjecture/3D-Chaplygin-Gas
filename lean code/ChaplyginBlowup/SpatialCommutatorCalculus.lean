import ChaplyginBlowup.SpatialCoefficientDifferentiation

/-! The finite-difference commutator on bounded spatial Hilbert operators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def spatialDifferenceCLM (e : Space) (h : ℝ) :
    HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  h⁻¹ • ((translateSpatialL2 (E := K) (h • e)).toLinearIsometry.toContinuousLinearMap - 1)

private theorem spatialDifferenceCLM_apply (e : Space) (h : ℝ) (u : HilbertSpatialL2 K) :
    spatialDifferenceCLM e h u = spatialDifference e h u := rfl

theorem spatialDifferenceCommutator_comp (e : Space) (h : ℝ)
    (A B : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) (u : HilbertSpatialL2 K) :
    spatialDifferenceCommutator e h (A.comp B) u =
      spatialDifferenceCommutator e h A (B u) + A (spatialDifferenceCommutator e h B u) := by
  simp only [spatialDifferenceCommutator,comp_apply,map_sub]
  abel

theorem spatialDifferenceCommutator_add (e : Space) (h : ℝ)
    (A B : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) (u : HilbertSpatialL2 K) :
    spatialDifferenceCommutator e h (A + B) u =
      spatialDifferenceCommutator e h A u + spatialDifferenceCommutator e h B u := by
  simp only [spatialDifferenceCommutator,← spatialDifferenceCLM_apply, add_apply,map_add]
  abel

theorem spatialDifferenceCommutator_sub (e : Space) (h : ℝ)
    (A B : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) (u : HilbertSpatialL2 K) :
    spatialDifferenceCommutator e h (A - B) u =
      spatialDifferenceCommutator e h A u - spatialDifferenceCommutator e h B u := by
  simp only [spatialDifferenceCommutator,← spatialDifferenceCLM_apply, sub_apply,map_sub]
  abel

/-- The commutator tends strongly to the differentiated product when each
factor has its own strong commutator limit. -/
theorem tendsto_spatialDifferenceCommutator_comp (e : Space)
    (A B DA DB : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (hA : ∀ u : HilbertSpatialL2 K,
      Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) A u) atTop (𝓝 (DA u)))
    (hB : ∀ u : HilbertSpatialL2 K,
      Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) B u) atTop (𝓝 (DB u)))
    (u : HilbertSpatialL2 K) :
    Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) (A.comp B) u) atTop
      (𝓝 ((DA.comp B + A.comp DB) u)) := by
  have hb : Tendsto (fun n => A (spatialDifferenceCommutator e (differenceStep n) B u)) atTop (𝓝 (A (DB u))) :=
    (A.continuous.tendsto (DB u)).comp (hB u)
  simpa only [spatialDifferenceCommutator_comp,add_apply,comp_apply] using (hA (B u)).add hb

end ChaplyginBlowup
