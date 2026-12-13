import ChaplyginBlowup.AcousticSpatialApproximationReadout

/-! The spatially convolved pressure and potential have the exact
finite-budget representatives on the original closed time slab. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology Pointwise

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2700000 in
/-- Use the same two closed traces for the canonical acoustic state,
the joint continuity statements and the compact spatial endpoints. -/
theorem spatialConvolution_acoustic_state_readout {T : ℝ} (hT : 0 ≤ T)
    (P Ψ : Trace T ScalarL2) (κ : ScalarTest)
    {K : Set Space} (hK : IsCompact K)
    (hPs : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → P t x = 0)
    (hΨs : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → Ψ t x = 0) :
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT P z.1 y) z.2
    let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT Ψ z.1 y) z.2
    let U := Variables.ofFields p ψ
    let S := tsupport (κ : Space → ℝ)+K
    IsCompact S ∧ U.Sobolev (timeMeasure T) ∧ Continuous U.p ∧ Continuous U.q ∧ Continuous U.potential ∧
    (∀ t x, x ∉ S → U.p (t,x) = 0 ∧ U.q (t,x) = 0 ∧ U.potential (t,x) = 0) ∧
    (∀ t : ℝ, Continuous (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x))) := by
  intro p ψ U S
  obtain ⟨hS,hpK,_⟩ := spatialConvolution_trace_common_support hT P κ hK hPs
  obtain ⟨_,hψK,hqK⟩ := spatialConvolution_trace_common_support hT Ψ κ hK hΨs
  have hp := continuous_spatialConvolution_trace hT P κ
  have hψ := continuous_spatialConvolution_trace hT Ψ κ
  have hq := continuous_gradient_spatialConvolution_trace hT Ψ κ
  have hP (t : ℝ) : HasCompactSupport (fun x => p (t,x)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (hpK t)
  have hΨ (t : ℝ) : HasCompactSupport (fun x => ψ (t,x)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (hψK t)
  have hSmooth (t : ℝ) : ContDiff ℝ ∞ (fun x => ψ (t,x)) :=
    contDiff_spatialConvolution_trace_slice hT Ψ κ t
  have hU : U.Sobolev (timeMeasure T) := Variables.sobolev_ofFields_of_spatially_smooth_potential
    hp.aestronglyMeasurable hψ.aestronglyMeasurable hq.aestronglyMeasurable
    (Eventually.of_forall fun t => ⟨hSmooth t,hΨ t⟩)
  refine ⟨hS,hU,hp,hq,hψ,?_,fun t => ⟨hp.comp (continuous_const.prodMk continuous_id),hP t,hSmooth t,hΨ t⟩⟩
  intro t x hx
  have hp₀ : p (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => p (t,y)) fun h => hx (hpK t h)
  have hψ₀ : ψ (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => ψ (t,y)) fun h => hx (hψK t h)
  exact ⟨hp₀,hqK t x hx,hψ₀⟩


set_option maxHeartbeats 2600000 in
/-- The compact spatial approximation has finite time-supremum and
local-energy norms on the original closed slab. -/
theorem continuous_compact_acoustic_norms_finite {T : ℝ} {p ψ : SpaceTime → ℝ}
    {S : Set Space} (hS : IsCompact S) :
    let τ := timeMeasure T
    let U := Variables.ofFields p ψ
    Continuous U.p → Continuous U.q → Continuous U.potential →
    (∀ t x, x ∉ S → U.p (t,x) = 0 ∧ U.q (t,x) = 0 ∧ U.potential (t,x) = 0) →
    (⨆ t : Icc 0 T, kineticL2 p ψ t) ≠ ⊤ ∧ localEnergy τ U.size ≠ ⊤ := by
  intro τ U hp hq hψ hS₀
  let V (z : SpaceTime) := max |U.p z| (max ‖U.q z‖ |U.potential z|)
  have hV : Continuous V := hp.abs.max (hq.norm.max hψ.abs)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hV.continuousOn
  let B := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  have hAll (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      |U.p (t,x)| ≤ B ∧ ‖U.q (t,x)‖ ≤ B ∧ |U.potential (t,x)| ≤ B := by
    by_cases hx : x ∈ S
    · have hV₀ : V (t,x) ≤ B := (le_abs_self _).trans ((hM (t,x) ⟨ht,hx⟩).trans (le_max_right _ _))
      exact ⟨(le_max_left ..).trans hV₀,
        ((le_max_left ..).trans (le_max_right _ _)).trans hV₀,
        ((le_max_right ..).trans (le_max_right _ _)).trans hV₀⟩
    · obtain ⟨hp₀,hq₀,hψ₀⟩ := hS₀ t x hx
      simpa only [hp₀,hq₀,hψ₀,abs_zero,norm_zero,and_self] using hB
  have hμ : IsFiniteMeasure ((volume : Measure Space).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  let F : Space → ℝ := S.indicator (fun _ => 2*B)
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict hS.measurableSet).mpr (memLp_const _)
  constructor
  · apply ne_top_of_le_ne_top hF.2.ne
    apply iSup_le
    intro t
    apply eLpNorm_mono_real
    intro x
    by_cases hx : x ∈ S
    · have hpq := hAll t t.property x
      rw [show F x = 2*B from indicator_of_mem hx _,Real.norm_of_nonneg
        (show 0 ≤ U.kinetic (t,x) from Real.sqrt_nonneg _)]
      linarith only [U.kinetic_le_components (t,x),hpq.1,hpq.2.1]
    · obtain ⟨hp₀,hq₀,_⟩ := hS₀ t x hx
      rw [show F x = 0 from indicator_of_notMem hx _]
      change ‖U.kinetic ((t:ℝ),x)‖ ≤ 0
      simp [Variables.kinetic,hp₀,hq₀]
  · let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
    obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_norm.continuousOn
    let r := max 1 R
    have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    have hSupp (x : Space) (hx : r < ‖x‖) : x ∉ S := by
      intro h
      have hle : ‖x‖ ≤ R := by simpa only [Real.norm_of_nonneg (norm_nonneg x)] using hR x h
      exact hx.not_ge (hle.trans (le_max_right _ _))
    have ht : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
    exact (localEnergy_finite_of_bounded_support τ U hr hB
      (ht.mono fun t h => hAll t h)
      (Eventually.of_forall fun t x hx => hS₀ t x (hSupp x hx))).ne

end ChaplyginBlowup.Acoustic
