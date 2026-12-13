import ChaplyginBlowup.AcousticSpatialConvolutionTrace
import ChaplyginBlowup.CompactTimeIntegral

/-! Compact continuous coefficients of the physical energy and momentum
work after one fixed space-only convolution. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- A continuous factor on the closed slab that vanishes outside a fixed
compact set is bounded on the original slab by a spatial indicator. -/
theorem exists_ae_bound_of_continuousOn_common_support {T : ℝ} {K : Set Space}
    (hK : IsCompact K) {W : SpaceTime → ℝ}
    (hW : ContinuousOn W (Icc 0 T ×ˢ (univ : Set Space)))
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W (t,x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂(timeMeasure T).prod volume,
        ‖W z‖ ≤ C * K.indicator (fun _ : Space => (1:ℝ)) z.2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hW.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  have hT : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := (volume : Measure Space))).ae hT]
    with z hz
  by_cases hx : z.2 ∈ K
  · simpa [hx] using (hM z ⟨Ioc_subset_Icc_self hz,hx⟩).trans (le_max_right 0 M)
  · simp [hx,hS z.1 (Ioc_subset_Icc_self hz) z.2 hx]

/-- The spatial integrals of the same compact continuous factors exist
at both physical time endpoints. -/
theorem integrable_restrict_time_of_continuousOn_common_support {T : ℝ} {K : Set Space}
    (hK : IsCompact K) {W : SpaceTime → ℝ}
    (hW : ContinuousOn W (Icc 0 T ×ˢ (univ : Set Space)))
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W (t,x) = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => W (t,x)) volume := by
  have hC : Continuous (fun x => W (t,x)) := by
    apply continuousOn_univ.mp
    exact hW.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,trivial⟩)
  apply hC.integrable_of_hasCompactSupport
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (hS t ht x h)

/-- Joint measurability from continuity on the closed slab, with no
condition on a representative off the physical time interval. -/
theorem aestronglyMeasurable_timeMeasure_prod_of_continuousOn {T : ℝ} {W : SpaceTime → ℝ}
    (hW : ContinuousOn W (Icc 0 T ×ˢ (univ : Set Space))) :
    AEStronglyMeasurable W ((timeMeasure T).prod volume) := by
  let S := Ioc (0:ℝ) T ×ˢ (univ : Set Space)
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have h := (hW.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable hS
    (μ := (volume : Measure SpaceTime))
  have he : (volume : Measure SpaceTime).restrict S = (timeMeasure T).prod volume := by
    change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioc 0 T ×ˢ univ) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rwa [← he]

end ChaplyginBlowup.Acoustic
