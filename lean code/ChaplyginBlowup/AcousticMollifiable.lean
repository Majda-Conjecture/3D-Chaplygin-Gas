import ChaplyginBlowup.MollifiedSliceTraces
import ChaplyginBlowup.AcousticSmoothEnergyLimit

/-! After extension by zero in time, mollification preserves the homogeneous Sobolev potentials of the energy field and both parts of the source. -/
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

/-- The integrability used to smooth the actual fields. Both types of finite
source norm below yield these properties after extending the time interval. -/
structure Variables.Mollifiable (U : Variables ℝ) : Prop where
  p_loc : LocallyIntegrable U.p volume
  q_loc : LocallyIntegrable U.q volume
  radial_loc : LocallyIntegrable U.radial volume
  p_ext : ordinaryNorm volume (spatialExterior U.p) ≠ ⊤
  q_ext : ordinaryNorm volume (spatialExterior U.q) ≠ ⊤
  radial_ext : ordinaryNorm volume (spatialExterior U.radial) ≠ ⊤

theorem Variables.Mollifiable.potential_loc {U : Variables ℝ} (h : U.Mollifiable) :
    LocallyIntegrable U.potential volume := by
  apply (h.radial_loc.mul_continuous (g := fun w : SpaceTime => ‖w.2‖) continuous_snd.norm).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with w hw
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)

private theorem ordinary_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    (τ : Measure ℝ) {u : SpaceTime → E} {D : SpaceTime → ℝ} (hD : ∀ z, ‖u z‖ ≤ D z) :
    ordinaryNorm τ u ≤ ordinaryNorm τ D :=
  lintegral_mono fun t => eLpNorm_mono_real (fun x => hD (t,x))

private theorem exterior_ordinary_le {E : Type*} [NormedAddCommGroup E]
    (τ : Measure ℝ) (u : SpaceTime → E) : ordinaryNorm τ (spatialExterior u) ≤ ordinaryNorm τ u :=
  lintegral_mono fun _ => eLpNorm_mono fun x => by
    by_cases hx : 1 ≤ ‖x‖ <;> simp [spatialExterior,hx]

private theorem weighted_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    (τ : Measure ℝ) {u : SpaceTime → E} {D : SpaceTime → ℝ} (hD : ∀ z, ‖u z‖ ≤ D z) :
    sourceNorm τ u ≤ sourceNorm τ D :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (eLpNorm_mono_real hD) _

private theorem extend_radial (U : Variables ℝ) (I : Set ℝ) :
    (U.extend I).radial = extendTime I U.radial := by
  funext z
  by_cases h : z.1 ∈ I <;> simp [Variables.radial,Variables.extend,extendTime,h]

private theorem ordinary_component_mollifiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : SpaceTime → E) (hm : AEStronglyMeasurable u volume)
    {D : SpaceTime → ℝ} (hD : ordinaryNorm volume D ≠ ⊤) (h : ∀ z, ‖u z‖ ≤ D z) :
    LocallyIntegrable u volume ∧ ordinaryNorm volume (spatialExterior u) ≠ ⊤ := by
  have hf : ordinaryNorm volume u ≠ ⊤ := ne_top_of_le_ne_top hD (ordinary_le_of_norm_le volume h)
  exact ⟨ordinary_locallyIntegrable hm hf,ne_top_of_le_ne_top hf (exterior_ordinary_le volume u)⟩

/-- No extra assumption on a potential or on its zero extension is used here. -/
theorem Variables.Sobolev.ordinary_mollifiable {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hf : ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤) :
    (U.extend I).Mollifiable := by
  let V := U.extend I
  change V.Mollifiable
  have hV : V.Sobolev volume := hU.extend_time hI
  have hK : ordinaryNorm volume V.kinetic ≠ ⊤ := by
    rwa [extend_kinetic, ordinaryNorm_time_indicator I hI]
  have hS : ordinaryNorm volume V.size ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num : (3:ℝ≥0∞) ≠ ⊤) hK) hV.ordinary_bound
  obtain ⟨ip,hp⟩ := ordinary_component_mollifiable V.p hV.p_meas hS
    (fun z => by simpa only [Real.norm_eq_abs] using (V.components_le_size z).1)
  obtain ⟨iq,hq⟩ := ordinary_component_mollifiable V.q hV.q_meas hS (fun z => (V.components_le_size z).2.1)
  obtain ⟨ir,hr⟩ := ordinary_component_mollifiable V.radial hV.radial_meas hS
    (fun z => by simpa only [Real.norm_eq_abs] using (V.components_le_size z).2.2)
  exact ⟨ip,iq,ir,hp,hq,hr⟩

private theorem weighted_component_mollifiable {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    (hI : MeasurableSet I) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : SpaceTime → E) (hm : AEStronglyMeasurable u ((volume.restrict I).prod volume))
    {D : SpaceTime → ℝ} (hD : sourceNorm (volume.restrict I) D ≠ ⊤) (h : ∀ z, ‖u z‖ ≤ D z) :
    LocallyIntegrable (extendTime I u) volume ∧ ordinaryNorm volume (spatialExterior (extendTime I u)) ≠ ⊤ := by
  have hu : sourceNorm (volume.restrict I) u ≠ ⊤ :=
    ne_top_of_le_ne_top hD (weighted_le_of_norm_le (volume.restrict I) h)
  have hExt : sourceNorm volume (extendTime I u) ≠ ⊤ := by
    rwa [extendTime,sourceNorm_time_indicator I hI]
  exact ⟨locallyIntegrable_of_sourceNorm (extendTime_meas hI hm) hExt,
    spatialExterior_ordinary_extend_finite hI hm hu⟩

theorem Variables.Sobolev.weighted_mollifiable {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hf : sourceNorm (volume.restrict I) U.kinetic ≠ ⊤) :
    (U.extend I).Mollifiable := by
  let τ := (volume : Measure ℝ).restrict I
  have hS : sourceNorm τ U.size ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num : (9:ℝ≥0∞) ≠ ⊤) hf) hU.weighted_bound
  obtain ⟨ip,hp⟩ := weighted_component_mollifiable hI U.p hU.p_meas hS
    (fun z => by simpa only [Real.norm_eq_abs] using (U.components_le_size z).1)
  obtain ⟨iq,hq⟩ := weighted_component_mollifiable hI U.q hU.q_meas hS (fun z => (U.components_le_size z).2.1)
  have hrad : LocallyIntegrable (U.extend I).radial volume ∧
      ordinaryNorm volume (spatialExterior (U.extend I).radial) ≠ ⊤ := by
    rw [extend_radial]
    exact weighted_component_mollifiable hI U.radial hU.radial_meas hS
      (fun z => by simpa only [Real.norm_eq_abs] using (U.components_le_size z).2.2)
  exact ⟨ip,iq,hrad.1,hp,hq,hrad.2⟩

def Variables.mollified (U : Variables ℝ) (n : ℕ) : Variables ℝ :=
  Variables.ofFields (mollify (smoothingKernel n) U.p) (mollify (smoothingKernel n) U.potential)

theorem Variables.Mollifiable.mollified_q {U : Variables ℝ} (hi : U.Mollifiable)
    (hU : U.Sobolev volume) (n : ℕ) (z : SpaceTime) :
    (U.mollified n).q z = mollify (smoothingKernel n) U.q z := by
  have hψ := smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 hi.potential_loc
  rw [show (U.mollified n).q z = gradient (fun y => mollify (smoothingKernel n) U.potential (z.1,y)) z.2 from rfl,
    ← spatialGradient_slice (hψ.differentiable (by simp) z)]
  exact hU.mollify_gradient_of_radial hi.radial_loc hi.q_loc n z

theorem Variables.Mollifiable.mollified_trace {U : Variables ℝ} (hi : U.Mollifiable)
    (hU : U.Sobolev volume) (n : ℕ) (t : ℝ) : EnergyTraceAt (U.mollified n) t := by
  have hψ := smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 hi.potential_loc
  have hs : ContDiff ℝ ∞ (fun x : Space => mollify (smoothingKernel n) U.potential (t,x)) :=
    hψ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨mollify_slice_memLp_of_exterior hi.p_loc hi.p_ext n t,
    smooth_canonical_of_radial hs ?_ ?_⟩
  · have eq : gradient (fun x : Space => mollify (smoothingKernel n) U.potential (t,x)) =
        fun x => mollify (smoothingKernel n) U.q (t,x) := funext fun x => hi.mollified_q hU n (t,x)
    rw [eq]
    exact mollify_slice_memLp_of_exterior hi.q_loc hi.q_ext n t
  · exact mollified_radial_slice_memLp hi.potential_loc
      (hi.radial_loc.aestronglyMeasurable.indicator measurableSet_spatialExterior) hi.radial_ext n t

theorem Variables.Mollifiable.mollified_sobolev {U : Variables ℝ} (hi : U.Mollifiable)
    (hU : U.Sobolev volume) (n : ℕ) (τ : Measure ℝ) : (U.mollified n).Sobolev τ := by
  obtain ⟨hκ,hK,_⟩ := smoothingKernel_properties n
  refine ⟨(smooth_mollify hκ hK hi.p_loc).continuous.aestronglyMeasurable, ?_,
    (smooth_mollify hκ hK hi.potential_loc).continuous.aestronglyMeasurable,
    Eventually.of_forall fun t => (hi.mollified_trace hU n t).2⟩
  rw [show (U.mollified n).q = mollify (smoothingKernel n) U.q from funext (hi.mollified_q hU n)]
  exact (smooth_mollify hκ hK hi.q_loc).continuous.aestronglyMeasurable

theorem Variables.Mollifiable.mollified_size_ae {U : Variables ℝ} (hi : U.Mollifiable)
    (hU : U.Sobolev volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => (U.mollified n).size z) atTop (𝓝 (U.size z)) := by
  filter_upwards [mollify_ae_limit hi.p_loc,mollify_ae_limit hi.q_loc,mollify_ae_limit hi.potential_loc]
    with z hp hq hψ
  have hq' : Tendsto (fun n => (U.mollified n).q z) atTop (𝓝 (U.q z)) := by
    simpa only [hi.mollified_q hU] using hq
  have hp' : Tendsto (fun n => (U.mollified n).p z) atTop (𝓝 (U.p z)) := hp
  have hψ' : Tendsto (fun n => (U.mollified n).potential z) atTop (𝓝 (U.potential z)) := hψ
  unfold Variables.size localEnergySize
  exact (Real.continuous_sqrt.tendsto _).comp
    (((hp'.pow 2).add (hq'.norm.pow 2)).add ((hψ'.div_const ‖z.2‖).pow 2))

end ChaplyginBlowup.Acoustic
