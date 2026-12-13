import ChaplyginBlowup.TransverseLabelAngleMeasure
import ChaplyginBlowup.WeightedFlowMeasure

/-! The physical period cylinder carries the original radial measure in
space. The inverse particle map changes only the spatial factor. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open Acoustic

def profileCylinderMeasure (a R : ℝ) : Measure (Space × ℝ) :=
  (densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)).prod
    ((volume : Measure ℝ).restrict (Ico 0 (2*Real.pi)))

theorem profileCylinderMeasure_zero_weight (R : ℝ) :
    profileCylinderMeasure 0 R = (volume : Measure Space).prod (volume.restrict (Ico 0 (2*Real.pi))) := by
  simp [profileCylinderMeasure,densityMeasure,conjugatingWeight]

theorem transverseWeightedLabelAngleMeasure_zero_weight (ℓ R : ℝ) :
    transverseWeightedLabelAngleMeasure ℓ 0 R = transverseLabelAngleMeasure ℓ := by
  simp [transverseWeightedLabelAngleMeasure,transverseLabelAngleMeasure,transverseLabelAngleDensity,conjugatingWeight]

set_option maxHeartbeats 6800000 in
theorem map_transverseWeightedLabelAngleMeasure_eq_restrict_cylinder (ℓ a R : ℝ) :
    (transverseWeightedLabelAngleMeasure ℓ a R).map Subtype.val =
      (profileCylinderMeasure a R).restrict (Metric.closedBall 0 (ℓ/2) ×ˢ univ) := by
  let w (x : Space) := ENNReal.ofReal (conjugatingWeight a R x ^ 2)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (((conjugatingWeight_contDiff a R).pow 2).continuous.measurable)
  rw [map_transverseWeightedLabelAngleMeasure,profileCylinderMeasure]
  change ((volume : Measure (Space × ℝ)).restrict (transverseLabelAngleRegion ℓ)).withDensity
    (fun z => w z.1) = (((volume : Measure Space).withDensity w).prod (volume.restrict (Ico 0 (2*Real.pi)))).restrict
      (Metric.closedBall 0 (ℓ/2) ×ˢ univ)
  rw [← Measure.restrict_prod_eq_prod_univ,restrict_withDensity measurableSet_closedBall,prod_withDensity_left hw]
  congr 1
  change ((volume : Measure Space).prod (volume : Measure ℝ)).restrict
    (Metric.closedBall 0 (ℓ/2) ×ˢ Ico 0 (2*Real.pi)) = _
  exact (Measure.prod_restrict _ _).symm

set_option maxHeartbeats 6300000 in
theorem map_profileCylinderMeasure_le_of_inverse {X Y : Space → Space}
    (hY : Continuous Y) (hX : ContDiff ℝ 1 X) (hYX : LeftInverse Y X) (hXY : LeftInverse X Y)
    {a R D J : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hD : ∀ y, ‖X y-y‖ ≤ D) (hJ : ∀ y, |(fderiv ℝ X y).det| ≤ J) :
    let C := (1+D/R)^(2*a)*J
    (profileCylinderMeasure a R).map (Prod.map Y id) ≤ ENNReal.ofReal C • profileCylinderMeasure a R := by
  intro C
  let ρ := densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)
  let μ := (volume : Measure ℝ).restrict (Ico 0 (2*Real.pi))
  have hρ : IsLocallyFiniteMeasure ρ := IsLocallyFiniteMeasure.withDensity_ofReal
    (((conjugatingWeight_contDiff a R).pow 2).continuous)
  have hρS : SigmaFinite ρ := sigmaFinite_of_locallyFinite
  change (ρ.prod μ).map (Prod.map Y id) ≤ ENNReal.ofReal C • (ρ.prod μ)
  rw [← Measure.map_prod_map _ _ hY.measurable measurable_id, Measure.map_id, ← Measure.prod_smul_left]
  exact Measure.prod_mono (map_conjugatingWeight_le_of_inverse hY hX hYX hXY ha hR hD hJ) le_rfl

end ChaplyginBlowup.Ray
