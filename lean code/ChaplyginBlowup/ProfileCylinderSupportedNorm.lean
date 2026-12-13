import ChaplyginBlowup.ProfileCylinderMeasure

/-! The full cylinder norm of a supported profile is exactly the norm
on the original label ball and period, also for individual actual jets. -/

noncomputable section

open Set MeasureTheory Function
open scoped ENNReal
namespace ChaplyginBlowup.Ray

variable {E : Type*} [NormedAddCommGroup E]

set_option maxHeartbeats 7100000 in
theorem memLp_and_lpNorm_profileCylinder_of_labelSupport {ℓ a R : ℝ} (u : Space × ℝ → E)
    (hu : Continuous u) (hSupport : support u ⊆ (Metric.closedBall 0 (ℓ/2) ×ˢ univ))
    (p : ℝ≥0∞) (h : MemLp (fun z : transverseLabelAngleRegion ℓ => u z) p
      (transverseWeightedLabelAngleMeasure ℓ a R)) :
    MemLp u p (profileCylinderMeasure a R) ∧ lpNorm u p (profileCylinderMeasure a R) =
      lpNorm (fun z : transverseLabelAngleRegion ℓ => u z) p (transverseWeightedLabelAngleMeasure ℓ a R) := by
  let μ := profileCylinderMeasure a R
  let ν := transverseWeightedLabelAngleMeasure ℓ a R
  let S : Set (Space × ℝ) := Metric.closedBall 0 (ℓ/2) ×ˢ univ
  have hm : AEMeasurable (Subtype.val : transverseLabelAngleRegion ℓ → Space × ℝ) ν :=
    measurable_subtype_coe.aemeasurable
  have hMeasure : ν.map Subtype.val = μ.restrict S := map_transverseWeightedLabelAngleMeasure_eq_restrict_cylinder ℓ a R
  have hOn : eLpNorm u p (μ.restrict S) = eLpNorm u p μ := eLpNorm_restrict_eq_of_support_subset hSupport
  have hMap : eLpNorm u p (μ.restrict S) = eLpNorm (fun z : transverseLabelAngleRegion ℓ => u z) p ν := by
    rw [← hMeasure]
    exact eLpNorm_map_measure hu.aestronglyMeasurable hm
  have hEq := hOn.symm.trans hMap
  have hMem : MemLp u p μ := ⟨hu.aestronglyMeasurable,hEq ▸ h.eLpNorm_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← toReal_eLpNorm hMem.1,← toReal_eLpNorm h.1,hEq]

end ChaplyginBlowup.Ray
