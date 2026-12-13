import ChaplyginBlowup.PhysicalWeightErrorSharp
import ChaplyginBlowup.LagrangianChangeOfVariables

/-! Bounds for the weight multiplier use the velocity on the physical slab. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem physicalWeightBound_of_slab_state {T d D V : ℝ} (hd : 0 < d)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ∈ Icc d D)
    (hv : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖ ≤ V) :
    ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ V+max (D^3) d⁻¹ := by
  have hI : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      z ∈ Ioo 0 T ×ˢ (univ : Set Space) := by
    rw [← slabVolume_eq_prod]
    exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  filter_upwards [hI,hv] with z hz hV
  obtain ⟨hlo,hhi⟩ := hc z.1 (Ioo_subset_Icc_self hz.1) z.2
  have hpos := hd.trans_le hlo
  rw [abs_of_pos hpos,abs_of_pos (inv_pos.mpr hpos)]
  exact add_le_add hV (max_le_max (pow_le_pow_left₀ hpos.le hhi 3) (inv_anti₀ hd hlo))

/-- The manuscript uses the actual essential supremum of the velocity
on the slab in the radius condition. -/
theorem physicalWeightBound_of_state_and_velocity_essSup {T d D : ℝ} (hd : 0 < d)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ∈ Icc d D)
    (hv : MemLp v ⊤ ((timeMeasure T).prod (volume : Measure Space))) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∀ᵐ z ∂μ, ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ (eLpNorm v ⊤ μ).toReal+max (D^3) d⁻¹ := by
  intro μ
  apply physicalWeightBound_of_slab_state hd hc
  rw [eLpNorm_exponent_top]
  have hfinite : eLpNormEssSup v μ ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using hv.2.ne
  filter_upwards [enorm_ae_le_eLpNormEssSup v μ] with z hz
  simpa only [toReal_enorm] using ENNReal.toReal_mono hfinite hz

theorem physicalWeightBound_of_global_caps {T d : ℝ} (hd : 0 < d)
    {C V : ℝ≥0} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hLo : ∀ t ∈ Icc 0 T, ∀ x, d ≤ c (t,x))
    (hc : ∀ t x, |c (t,x)| ≤ C) (hv : ∀ t x, ‖v (t,x)‖ ≤ V) :
    ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ (V:ℝ)+(C:ℝ)^3+d⁻¹ := by
  have h := physicalWeightBound_of_slab_state (v := v) hd
    (fun t ht x => ⟨hLo t ht x,(le_abs_self _).trans (hc t x)⟩)
    (Eventually.of_forall fun z => hv z.1 z.2)
  apply h.mono
  intro z hz
  rw [add_assoc]
  exact hz.trans (add_le_add le_rfl (max_le (le_add_of_nonneg_right (inv_nonneg.mpr hd.le))
    (le_add_of_nonneg_left (pow_nonneg C.coe_nonneg _))))

end ChaplyginBlowup.Acoustic
