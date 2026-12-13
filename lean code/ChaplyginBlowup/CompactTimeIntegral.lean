import ChaplyginBlowup.MomentumTime

/-! Integrating a smooth compactly supported slice on an open time interval. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic

private theorem continuous_spaceSlice {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {U : SpaceTime → E} (hU : ContinuousOn U (I ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ I) :
    Continuous (fun x => U (t,x)) :=
  continuousOn_univ.mp (hU.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht,trivial⟩))

theorem compact_timeIntegral_continuousOn {I : Set ℝ} (hI : IsCompact I)
    {K : Set Space} (hK : IsCompact K)
    {U : SpaceTime → ℝ} (hU : ContinuousOn U (I ×ˢ (univ : Set Space)))
    (hs : ∀ t ∈ I, ∀ x ∉ K, U (t,x) = 0) :
    ContinuousOn (fun t => ∫ x, U (t,x)) I := by
  obtain ⟨M,hM⟩ := (hI.prod hK).exists_bound_of_continuousOn
    (hU.mono (prod_mono Subset.rfl (subset_univ _)))
  let bound := K.indicator (fun _ : Space => M)
  have hB : Integrable bound volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  refine continuousOn_of_dominated (bound := bound)
    (fun t ht => (continuous_spaceSlice hU ht).aestronglyMeasurable) ?_ hB ?_
  · intro t ht
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [show bound x = M from indicator_of_mem hx (fun _ : Space => M)]
      exact hM (t,x) ⟨ht,hx⟩
    · simp [bound,hx,hs t ht x hx]
  · exact Eventually.of_forall fun x => hU.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs,trivial⟩)

set_option maxHeartbeats 2200000 in
theorem differentiate_compact_integral_on {I : Set ℝ} (hI : IsOpen I)
    {U V : SpaceTime → ℝ} (hU : ContinuousOn U (I ×ˢ (univ : Set Space)))
    (hV : ContinuousOn V (I ×ˢ (univ : Set Space)))
    (dU : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => U (s,x)) (V (t,x)) t)
    {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t ∈ I, ∀ x ∉ K, U (t,x) = 0) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x => V (t,x)) volume ∧
      HasDerivAt (fun s => ∫ x, U (s,x)) (∫ x, V (t,x)) t := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hClosedBall : Metric.closedBall t δ ⊆ I := fun z hz =>
    hBall (Metric.closedBall_subset_ball (half_lt_self hr) hz)
  let N := Metric.ball t δ
  have hN : N ⊆ I := Metric.ball_subset_closedBall.trans hClosedBall
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t δ).prod hK).exists_bound_of_continuousOn
    (hV.mono (prod_mono hClosedBall (subset_univ _)))
  let B := K.indicator (fun _ : Space => C)
  have hB : Integrable B volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  have hVzero (s : ℝ) (hsI : s ∈ I) (x : Space) (hx : x ∉ K) : V (s,x) = 0 := by
    have hz : (fun r => U (r,x)) =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [hI.mem_nhds hsI] with r hr using hs r hr x hx
    exact (dU s hsI x).unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hz)
  have hKU : HasCompactSupport (fun x => U (t,x)) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hs t ht x h)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := N)
    (F := fun s x => U (s,x)) (F' := fun s x => V (s,x))
    (Metric.ball_mem_nhds t hδ) ?_ ((continuous_spaceSlice hU ht).integrable_of_hasCompactSupport hKU)
    (continuous_spaceSlice hV ht).aestronglyMeasurable ?_ hB ?_
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    exact (continuous_spaceSlice hU (hN hs)).aestronglyMeasurable
  · filter_upwards with x
    intro s hsN
    by_cases hx : x ∈ K
    · rw [show B x = C from indicator_of_mem hx (fun _ : Space => C)]
      exact hC (s,x) ⟨Metric.ball_subset_closedBall hsN,hx⟩
    · simp [B,hx,hVzero s (hN hsN) x hx]
  · exact Eventually.of_forall fun x s hsN => dU s (hN hsN) x

end ChaplyginBlowup.Acoustic
