import ChaplyginBlowup.AcousticActualCutoffIntegrability
import ChaplyginBlowup.AcousticWeakCutPressureSource

/-! The true differentiated cutoff coefficient is a jointly integrable
force when paired with an original locally integrable physical field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1400000 in
/-- The first derivative of the actual compactly supported coefficient
uses a closed-slab within representative for integrability. In the open
slab it is exactly the original spacetime directional derivative. -/
theorem integrable_closedSlab_cutoffDirectional_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {F : SpaceTime → E} (hF : LocallyIntegrable F ((timeMeasure T).prod volume))
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ 1 a (Icc 0 T ×ˢ (univ : Set Space)))
    {K : Set Space} (hK : IsCompact K) (hS : ∀ z : SpaceTime, z.2 ∉ K → a z = 0)
    (e : SpaceTime) : Integrable (fun z => directional e a z • F z) ((timeMeasure T).prod volume) := by
  let τ := timeMeasure T
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let B := Icc (0:ℝ) T ×ˢ K
  let D (z : SpaceTime) := fderivWithin ℝ a S z e
  let W (z : SpaceTime) := D z • F z
  have hB : IsCompact B := isCompact_Icc.prod hK
  have hc : ContinuousOn D S := (ha.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (by simp)).clm_apply continuousOn_const
  have hi : IntegrableOn W B (τ.prod volume) :=
    (hF.integrableOn_isCompact hB).continuousOn_smul
      (hc.mono (prod_mono Subset.rfl (subset_univ _))) hB
  refine ((integrable_indicator_iff hB.measurableSet).mpr hi).congr ?_
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hTime]
    with z hz
  by_cases hx : z.2 ∈ K
  · rw [indicator_of_mem (show z ∈ B from ⟨Ioo_subset_Icc_self hz,hx⟩)]
    have hN : S ∈ 𝓝 z := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩) (prod_mono Ioo_subset_Icc_self Subset.rfl)
    dsimp only [W,D,directional]
    rw [fderivWithin_of_mem_nhds hN]
  · rw [indicator_of_notMem (show z ∉ B from fun h => hx h.2)]
    have haK : tsupport a ⊆ Prod.snd ⁻¹' K := by
      apply closure_minimal _ (hK.isClosed.preimage continuous_snd)
      intro x hxS
      by_contra hh
      exact hxS (hS x hh)
    have hz' : z ∉ tsupport a := fun h => hx (haK h)
    rw [directional,fderiv_of_notMem_tsupport ℝ hz',zero_apply,zero_smul]

end ChaplyginBlowup.Acoustic
