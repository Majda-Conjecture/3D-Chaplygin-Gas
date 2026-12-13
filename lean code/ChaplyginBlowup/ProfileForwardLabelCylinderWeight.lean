import ChaplyginBlowup.ProfileInverseFlowCarleman
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! Evaluate a fixed physical jet on the original forward label map.
The same spatial density is transported using the inverse Jacobian,
and restriction to the label ball only decreases the measured norm. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open DerivativeWeight

set_option maxHeartbeats 6100000 in
theorem profile_forwardLabel_orderedJet_le_weight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y : Space → Space}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ 1 Y) (hYX : LeftInverse Y X) (hXY : LeftInverse X Y)
    {ℓ a R Δ J A r s D H : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hDisp : ∀ y, ‖Y y-y‖ ≤ Δ) (hDet : ∀ y, |(fderiv ℝ Y y).det| ≤ J)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 0 ≤ s) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hXJet : ∀ n > 0, ∀ y, ‖iteratedFDeriv ℝ n X y‖ ≤ D*weight n A r)
    (u : Space × ℝ → E) (hu : ContDiff ℝ ∞ u) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let μ := profileCylinderMeasure a R
    let ν := transverseWeightedLabelAngleMeasure ℓ a R
    let U := u ∘ Prod.map X (id : ℝ → ℝ)
    let C := (1+Δ/R)^(2*a)*J
    let S := 2*(r*((D+1)*(4*s)+2)*Real.exp A)
    (∀ m, let j (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis u z m
      MemLp j p μ ∧ lpNorm j p μ ≤ H*weight m A s) →
    ContDiff ℝ ∞ U ∧ ∀ m,
      let j (y : transverseLabelAngleRegion ℓ) := orderedWordJet transverseLabelAngleAxis U y.val m
      MemLp j p ν ∧ lpNorm j p ν ≤ (C^(1/p).toReal*H)*weight m A S := by
  intro μ ν U C S hU
  have hF (m : ℕ) : MemLp (iteratedFDeriv ℝ m u) p μ ∧
      lpNorm (iteratedFDeriv ℝ m u) p μ ≤ H*weight m A (4*s) := by
    have hNorm (z : Space × ℝ) : ‖iteratedFDeriv ℝ m u z‖ ≤
        (4:ℝ)^m*‖orderedWordJet transverseLabelAngleAxis u z m‖ := by
      simpa only [iteratedFDerivWithin_univ] using
        norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ z) u hu.contDiffOn m
    have hCont := (contDiff_infty.mp hu m).continuous_iteratedFDeriv'
    have h := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hCont.aestronglyMeasurable (hU m).1
      (show 0 ≤ (4:ℝ)^m by positivity) hNorm
    refine ⟨h.1,(h.2.trans (mul_le_mul_of_nonneg_left (hU m).2 (by positivity))).trans_eq ?_⟩
    simp only [weight,mul_pow]
    ring
  obtain ⟨hSmooth,hNorm⟩ := inverseFlow_comp_profileCylinder_iteratedFDeriv_le_weight
    (X := Y) (Y := X) hX hY hXY hYX ha hR hDisp hDet hA hr (show 0 ≤ 4*s by positivity) hD hH hXJet u hu hp hF
  refine ⟨hSmooth,fun m => ?_⟩
  let j (y : Space × ℝ) := orderedWordJet transverseLabelAngleAxis U y m
  have hAll : MemLp j p μ ∧ lpNorm j p μ ≤ (C^(1/p).toReal*H)*weight m A S :=
    memLp_and_lpNorm_labelAngle_jet_le_weight hSmooth m (hNorm m)
  let e : transverseLabelAngleRegion ℓ → Space × ℝ := Subtype.val
  have he : AEMeasurable e ν := measurable_subtype_coe.aemeasurable
  have hMeasure : ν.map e ≤ μ :=
    (map_transverseWeightedLabelAngleMeasure_eq_restrict_cylinder ℓ a R).trans_le Measure.restrict_le_self
  have hj := hAll.1.mono_measure hMeasure
  have hSub := hj.comp_of_map he
  have hNormSub : lpNorm (j ∘ e) p ν ≤ lpNorm j p μ := by
    rw [← toReal_eLpNorm hSub.1,← eLpNorm_map_measure hj.1 he,← toReal_eLpNorm hAll.1.1]
    exact ENNReal.toReal_mono hAll.1.eLpNorm_ne_top (eLpNorm_mono_measure j hMeasure)
  exact ⟨hSub,hNormSub.trans hAll.2⟩

end ChaplyginBlowup.Ray
