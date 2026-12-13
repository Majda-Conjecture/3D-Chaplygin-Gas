import ChaplyginBlowup.AcousticMollifiable
import ChaplyginBlowup.AcousticCompactWorkFactors

/-! Joint integrability of the actual cutoff coefficients times the
ordinary or annular source on the original physical time slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

/-- Joint local integrability on the physical slab follows from the same
ordinary or annular source bound with the canonical homogeneous potential. -/
theorem Variables.Sobolev.locallyIntegrable_rate_fields {T : ℝ} {U : Variables ℝ}
    (hU : U.Sobolev (timeMeasure T))
    (hN : ordinaryNorm (timeMeasure T) U.kinetic ≠ ⊤ ∨
      sourceNorm (timeMeasure T) U.kinetic ≠ ⊤) :
    LocallyIntegrable U.p ((timeMeasure T).prod volume) ∧
      LocallyIntegrable U.q ((timeMeasure T).prod volume) ∧
      LocallyIntegrable U.potential ((timeMeasure T).prod volume) := by
  let I := Ioc (0:ℝ) T
  let τ := timeMeasure T
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict I) := ⟨by simp [I,Real.volume_Ioc]⟩
  have h := hN.elim (hU.ordinary_mollifiable measurableSet_Ioc) (hU.weighted_mollifiable measurableSet_Ioc)
  have hμ : τ.prod (volume : Measure Space) ≤ (volume : Measure SpaceTime) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hTime : ∀ᵐ t ∂τ, t ∈ I := ae_restrict_mem measurableSet_Ioc
  have ht := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hTime
  refine ⟨(h.p_loc.mono_measure hμ).congr ?_,(h.q_loc.mono_measure hμ).congr ?_,
    (h.potential_loc.mono_measure hμ).congr ?_⟩
  · filter_upwards [ht] with z hz
    change z.1 ∈ Ioc (0:ℝ) T at hz
    simp only [Variables.extend,extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T from hz)]
  · filter_upwards [ht] with z hz
    change z.1 ∈ Ioc (0:ℝ) T at hz
    simp only [Variables.extend,extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T from hz)]
  · filter_upwards [ht] with z hz
    change z.1 ∈ Ioc (0:ℝ) T at hz
    simp only [Variables.extend,extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T from hz)]

/-- Multiplying the actual locally integrable field by a continuous factor
supported on the compact spatial cutoff makes the kernel input jointly L¹. -/
theorem integrable_of_closedSlab_compact_factor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {F : SpaceTime → E}
    (hF : LocallyIntegrable F ((timeMeasure T).prod volume))
    {a : SpaceTime → ℝ} (ha : ContinuousOn a (Icc 0 T ×ˢ (univ : Set Space)))
    {K : Set Space} (hK : IsCompact K) (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, a (t,x) = 0) :
    Integrable (fun z => a z • F z) ((timeMeasure T).prod volume) := by
  let τ := timeMeasure T
  let W (z : SpaceTime) := a z • F z
  let B := Icc (0:ℝ) T ×ˢ K
  have hB : IsCompact B := isCompact_Icc.prod hK
  have hi : IntegrableOn W B (τ.prod volume) :=
    (hF.integrableOn_isCompact hB).continuousOn_smul
      (ha.mono (prod_mono Subset.rfl (subset_univ _))) hB
  refine ((integrable_indicator_iff hB.measurableSet).mpr hi).congr ?_
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hTime]
    with z hz
  by_cases hx : z.2 ∈ K
  · exact indicator_of_mem (show z ∈ B from ⟨hz,hx⟩) W
  · rw [indicator_of_notMem (show z ∉ B from fun h => hx h.2)]
    change 0 = a (z.1,z.2) • F z
    rw [hS z.1 hz z.2 hx,zero_smul]

/-- Apply a continuous coefficient to a locally integrable field on its
actual compact cutoff, in the given time measure. -/
theorem integrable_of_closedSlab_compact_operator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {u : SpaceTime → E} (hu : LocallyIntegrable u ((timeMeasure T).prod volume))
    {A : SpaceTime → E →L[ℝ] F} (ha : ContinuousOn A (Icc 0 T ×ˢ (univ : Set Space)))
    {K : Set Space} (hK : IsCompact K) (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, A (t,x) (u (t,x)) = 0) :
    Integrable (fun z => A z (u z)) ((timeMeasure T).prod volume) := by
  let τ := timeMeasure T
  let W (z : SpaceTime) := A z (u z)
  let B := Icc (0:ℝ) T ×ˢ K
  let μ := (τ.prod (volume : Measure Space)).restrict B
  have hB : IsCompact B := isCompact_Icc.prod hK
  have huB : Integrable u μ := hu.integrableOn_isCompact hB
  have haB := ha.mono (prod_mono Subset.rfl (subset_univ K))
  obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn haB
  have hA : AEStronglyMeasurable A μ := haB.aestronglyMeasurable hB.measurableSet
  have hApp : Continuous (fun x : (E →L[ℝ] F) × E => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have hi : IntegrableOn W B (τ.prod volume) := by
    apply (huB.norm.const_mul C).mono' (hApp.comp_aestronglyMeasurable (hA.prodMk huB.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem (μ := τ.prod (volume : Measure Space)) hB.measurableSet] with z hz
    exact ((A z).le_opNorm (u z)).trans (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _))
  refine ((integrable_indicator_iff hB.measurableSet).mpr hi).congr ?_
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hTime]
    with z hz
  by_cases hx : z.2 ∈ K
  · exact indicator_of_mem (show z ∈ B from ⟨hz,hx⟩) W
  · rw [indicator_of_notMem (show z ∉ B from fun h => hx h.2)]
    exact (hS z.1 hz z.2 hx).symm

end ChaplyginBlowup.Acoustic
