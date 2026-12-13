import ChaplyginBlowup.ConjugatingWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The labels are restricted to `|y| ≤ ℓ/2`, with one lift of the
angle on `[0, 2π)`. The two measures are the manuscript's Lebesgue
measure and the same measure with density `ϖ_R²`. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

def transverseLabelAngleRegion (ℓ : ℝ) : Set (Space × ℝ) :=
  Metric.closedBall 0 (ℓ/2) ×ˢ Ico 0 (2*Real.pi)

theorem measurableSet_transverseLabelAngleRegion (ℓ : ℝ) : MeasurableSet (transverseLabelAngleRegion ℓ) :=
  measurableSet_closedBall.prod measurableSet_Ico

def transverseLabelAngleDensity (a R : ℝ) (z : Space × ℝ) : ℝ :=
  Acoustic.conjugatingWeight a R z.1 ^ 2

theorem continuous_transverseLabelAngleDensity (a R : ℝ) : Continuous (transverseLabelAngleDensity a R) := by
  have h : Continuous (fun z : Space × ℝ => 1 + ‖z.1‖^2/R^2) :=
    continuous_const.add ((continuous_fst.norm.pow 2).div_const _)
  have hBase (z : Space × ℝ) : 1 + ‖z.1‖^2/R^2 ≠ 0 := by positivity
  exact (h.rpow_const fun z => Or.inl (hBase z)).pow 2

def transverseLabelAngleMeasure (ℓ : ℝ) : Measure (transverseLabelAngleRegion ℓ) :=
  Measure.comap Subtype.val (volume : Measure (Space × ℝ))

def transverseWeightedLabelAngleMeasure (ℓ a R : ℝ) : Measure (transverseLabelAngleRegion ℓ) :=
  Measure.comap Subtype.val (volume.withDensity fun z => ENNReal.ofReal (transverseLabelAngleDensity a R z))

theorem map_transverseLabelAngleMeasure (ℓ : ℝ) :
    (transverseLabelAngleMeasure ℓ).map Subtype.val = volume.restrict (transverseLabelAngleRegion ℓ) :=
  map_comap_subtype_coe (measurableSet_transverseLabelAngleRegion ℓ) _

theorem map_transverseWeightedLabelAngleMeasure (ℓ a R : ℝ) :
    (transverseWeightedLabelAngleMeasure ℓ a R).map Subtype.val =
      (volume.restrict (transverseLabelAngleRegion ℓ)).withDensity
        (fun z => ENNReal.ofReal (transverseLabelAngleDensity a R z)) := by
  rw [transverseWeightedLabelAngleMeasure, map_comap_subtype_coe (measurableSet_transverseLabelAngleRegion ℓ),
    restrict_withDensity (measurableSet_transverseLabelAngleRegion ℓ)]

private theorem finite_transverseLabelAngle_comap (ℓ : ℝ) (μ : Measure (Space × ℝ))
    [IsLocallyFiniteMeasure μ] : IsFiniteMeasure (Measure.comap (Subtype.val : transverseLabelAngleRegion ℓ → _) μ) := by
  constructor
  rw [comap_subtype_coe_apply (measurableSet_transverseLabelAngleRegion ℓ), image_univ, Subtype.range_coe]
  have hS : transverseLabelAngleRegion ℓ ⊆ Metric.closedBall (0 : Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi) :=
    Set.prod_mono subset_rfl (Ico_subset_Icc_self : Ico (0:ℝ) (2*Real.pi) ⊆ Icc 0 (2*Real.pi))
  have hCompact : IsCompact (Metric.closedBall (0 : Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi)) :=
    (isCompact_closedBall (0 : Space) (ℓ/2)).prod isCompact_Icc
  exact (measure_mono hS).trans_lt hCompact.measure_lt_top

instance (ℓ : ℝ) : IsFiniteMeasure (transverseLabelAngleMeasure ℓ) :=
  finite_transverseLabelAngle_comap ℓ volume

instance (ℓ a R : ℝ) : IsFiniteMeasure (transverseWeightedLabelAngleMeasure ℓ a R) := by
  let μ : Measure (Space × ℝ) := volume.withDensity fun z => ENNReal.ofReal (transverseLabelAngleDensity a R z)
  have : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume)
    (continuous_transverseLabelAngleDensity a R)
  exact finite_transverseLabelAngle_comap ℓ μ

theorem transverseLabelAngleMeasure_mutually_absolutelyContinuous (ℓ a R : ℝ) :
    transverseLabelAngleMeasure ℓ ≪ transverseWeightedLabelAngleMeasure ℓ a R ∧
      transverseWeightedLabelAngleMeasure ℓ a R ≪ transverseLabelAngleMeasure ℓ := by
  let μ : Measure (Space × ℝ) := volume
  let ρ (z : Space × ℝ) := ENNReal.ofReal (transverseLabelAngleDensity a R z)
  have hρ : Measurable ρ := (continuous_transverseLabelAngleDensity a R).measurable.ennreal_ofReal
  have hPos : ∀ᵐ z ∂μ, ρ z ≠ 0 := Filter.Eventually.of_forall fun z => by
    change ENNReal.ofReal (Acoustic.conjugatingWeight a R z.1 ^ 2) ≠ 0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (Acoustic.conjugatingWeight_pos a R z.1) 2))
  have h₁ : μ ≪ μ.withDensity ρ := withDensity_absolutelyContinuous' hρ.aemeasurable hPos
  have h₂ : μ.withDensity ρ ≪ μ := withDensity_absolutelyContinuous _ _
  have hs := measurableSet_transverseLabelAngleRegion ℓ
  constructor
  · intro s h
    change Measure.comap (Subtype.val : transverseLabelAngleRegion ℓ → _) (μ.withDensity ρ) s = 0 at h
    change Measure.comap (Subtype.val : transverseLabelAngleRegion ℓ → _) μ s = 0
    rw [comap_subtype_coe_apply hs] at h ⊢
    exact h₁ h
  · intro s h
    change Measure.comap (Subtype.val : transverseLabelAngleRegion ℓ → _) μ s = 0 at h
    change Measure.comap (Subtype.val : transverseLabelAngleRegion ℓ → _) (μ.withDensity ρ) s = 0
    rw [comap_subtype_coe_apply hs] at h ⊢
    exact h₂ h

end ChaplyginBlowup.Ray
