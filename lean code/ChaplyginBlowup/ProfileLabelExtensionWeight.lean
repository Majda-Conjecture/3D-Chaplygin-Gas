import ChaplyginBlowup.ProfileSmoothZeroExtension
import ChaplyginBlowup.ProfileCylinderSupportedNorm
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! The actual smooth zero extension retains the profile's measured
derivative class on the full label-period cylinder. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11500000 in
theorem labelProfile_zeroExtension_iteratedFDeriv_le_weight
    {ℓ a R : ℝ} {O : Set (Space × ℝ)} {K : Set Space} (hO : IsOpen O) (hK : IsClosed K)
    (hBall : K ⊆ Metric.closedBall 0 (ℓ/2)) (hKO : K ×ˢ (univ : Set ℝ) ⊆ O)
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O) (u : Space × ℝ → E) (hu : ContDiffOn ℝ ∞ u O)
    (hZero : ∀ x ∈ O, x.1 ∉ K → u x = 0) {p : ℝ≥0∞} {A r H : ℝ}
    (hU : ∀ m, let jet (z : transverseLabelAngleRegion ℓ) := orderedWordJet transverseLabelAngleAxis u (z:Space × ℝ) m
      MemLp jet p (transverseWeightedLabelAngleMeasure ℓ a R) ∧
      lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ a R) ≤ H*weight m A r) :
    let U := O.indicator u
    EqOn U u O ∧ ContDiff ℝ ∞ U ∧ tsupport U ⊆ K ×ˢ (univ : Set ℝ) ∧
      ∀ m, MemLp (iteratedFDeriv ℝ m U) p (profileCylinderMeasure a R) ∧
        lpNorm (iteratedFDeriv ℝ m U) p (profileCylinderMeasure a R) ≤ H*weight m A (4*r) := by
  intro U
  obtain ⟨hEq,hSmooth,hSup,hJet⟩ := contDiff_indicator_of_closed_support hO (hK.prod isClosed_univ) hKO u hu
    (fun x hx h => hZero x hx fun hy => h ⟨hy,mem_univ _⟩)
  refine ⟨hEq,hSmooth,hSup,fun m => ?_⟩
  have hCont := (contDiff_infty.mp hSmooth m).continuous_iteratedFDeriv'
  have hPoint (z : transverseLabelAngleRegion ℓ) :
      ‖iteratedFDeriv ℝ m U (z:Space × ℝ)‖ ≤ 4^m*‖orderedWordJet transverseLabelAngleAxis u (z:Space × ℝ) m‖ := by
    have hz := hRegion z.property
    have he : iteratedFDeriv ℝ m U (z:Space × ℝ) = iteratedFDerivWithin ℝ m u O (z:Space × ℝ) := (hJet m).1 hz
    rw [he]
    exact norm_iteratedFDerivWithin_le_labelAngle_jet hO hz u hu m
  have hC : Continuous (fun z : transverseLabelAngleRegion ℓ => iteratedFDeriv ℝ m U (z:Space × ℝ)) :=
    hCont.comp continuous_subtype_val
  have hSub := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hC.aestronglyMeasurable (hU m).1
    (show 0 ≤ (4:ℝ)^m by positivity) hPoint
  have hSupport : support (iteratedFDeriv ℝ m U) ⊆ Metric.closedBall 0 (ℓ/2) ×ˢ (univ : Set ℝ) :=
    subset_closure.trans ((hJet m).2.trans (Set.prod_mono hBall subset_rfl))
  obtain ⟨hMem,hNorm⟩ := memLp_and_lpNorm_profileCylinder_of_labelSupport (iteratedFDeriv ℝ m U) hCont hSupport p hSub.1
  refine ⟨hMem,?_⟩
  rw [hNorm]
  refine (hSub.2.trans (mul_le_mul_of_nonneg_left (hU m).2 (by positivity))).trans_eq ?_
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup.Ray
