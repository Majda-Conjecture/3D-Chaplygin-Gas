import ChaplyginBlowup.DyadicMollification
import ChaplyginBlowup.MollifiedWeakGradient
import ChaplyginBlowup.CutoffTraces

/-! Extend the weighted source by zero outside the time interval. The cutoff in time preserves the spatial gradient of the homogeneous Sobolev potential. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

def extendTime {E : Type*} [Zero E] (I : Set ℝ) (u : SpaceTime → E) : SpaceTime → E :=
  (Prod.fst ⁻¹' I : Set SpaceTime).indicator u

private theorem restricted_time_measure (I : Set ℝ) :
    (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' I) = (volume.restrict I).prod volume := by
  have e : (Prod.fst ⁻¹' I : Set SpaceTime) = I ×ˢ univ := by ext; simp
  change (volume.prod volume).restrict _ = _
  rw [e,← Measure.prod_restrict,Measure.restrict_univ]

theorem extendTime_meas {E : Type*} [NormedAddCommGroup E] {I : Set ℝ} (hI : MeasurableSet I)
    {u : SpaceTime → E} (hm : AEStronglyMeasurable u ((volume.restrict I).prod volume)) :
    AEStronglyMeasurable (extendTime I u) volume := by
  apply (aestronglyMeasurable_indicator_iff (hI.preimage measurable_fst)).mpr
  simpa only [restricted_time_measure] using hm

private theorem sourceNorm_congr {E : Type*} [NormedAddCommGroup E] (τ : Measure ℝ) {u v : SpaceTime → E}
    (he : u =ᵐ[τ.prod volume] v) : sourceNorm τ u = sourceNorm τ v := by
  unfold sourceNorm
  exact tsum_congr fun _ => congrArg (_ * ·) (eLpNorm_congr_ae (ae_restrict_of_ae he))

theorem extendTime_sourceNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} (hI : MeasurableSet I) {u : SpaceTime → E}
    (hm : AEStronglyMeasurable u ((volume.restrict I).prod volume)) (hf : sourceNorm (volume.restrict I) u ≠ ⊤) :
    Tendsto (fun n => sourceNorm (volume.restrict I) (mollify (smoothingKernel n) (extendTime I u)-u)) atTop (𝓝 0) := by
  have h := mollify_sourceNorm_zero (extendTime_meas hI hm) (by rwa [extendTime,sourceNorm_time_indicator I hI])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => bot_le)
  have he : extendTime I u =ᵐ[(volume.restrict I).prod volume] u := by
    rw [← restricted_time_measure]
    exact (ae_restrict_mem (hI.preimage measurable_fst)).mono (fun _ hz => indicator_of_mem hz u)
  refine Eventually.of_forall fun n => ?_
  rw [sourceNorm_congr _ ((EventuallyEq.rfl (f := mollify (smoothingKernel n) (extendTime I u))).sub he.symm)]
  exact sourceNorm_time_mono Measure.restrict_le_self _

def Variables.extend (I : Set ℝ) (U : Variables ℝ) : Variables ℝ :=
  ⟨extendTime I U.p,extendTime I U.q,extendTime I U.potential⟩

private theorem potential_zero : potentialOf 0 = 0 :=
  (unique_potential volume 1 (by simp) (gradientSpace volume).zero_mem).unique
    (potentialOf_mem 0) (homogeneousSpace volume).zero_mem

theorem Variables.Sobolev.extend_time {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) : (U.extend I).Sobolev volume := by
  refine ⟨extendTime_meas hI hU.p_meas,extendTime_meas hI hU.q_meas,extendTime_meas hI hU.potential_meas,?_⟩
  filter_upwards [(ae_restrict_iff' hI).mp hU.slices] with t ht
  by_cases hi : t ∈ I
  · simpa [Variables.extend,extendTime,hi] using ht hi
  · refine ⟨0,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hx
      simpa [Variables.extend, extendTime, hi] using hx.symm
    · rw [potential_zero]
      filter_upwards [Lp.coeFn_zero ℝ 6 (volume : Measure Space)] with x hx
      simpa [Variables.extend, extendTime, hi] using hx.symm

private theorem sourceNorm_le_real {E : Type*} [NormedAddCommGroup E] (τ : Measure ℝ)
    {u : SpaceTime → E} {v : SpaceTime → ℝ} (h : ∀ z, ‖u z‖ ≤ v z) : sourceNorm τ u ≤ sourceNorm τ v :=
  ENNReal.tsum_le_tsum (fun _ => mul_le_mul_right (eLpNorm_mono_real h) _)

theorem Variables.p_le_kinetic (U : Variables ℝ) (z : SpaceTime) : ‖U.p z‖ ≤ U.kinetic z := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem extend_kinetic (U : Variables ℝ) (I : Set ℝ) :
    (U.extend I).kinetic = extendTime I U.kinetic := by
  funext z
  by_cases h : z.1 ∈ I <;> simp [Variables.extend,Variables.kinetic,extendTime,h]

theorem Variables.Sobolev.mollify_gradient_of_radial {V : Variables ℝ} (hv : V.Sobolev volume)
    (hr : LocallyIntegrable V.radial volume) (hq : LocallyIntegrable V.q volume) (n : ℕ) (z : SpaceTime) :
    spatialGradient (mollify (smoothingKernel n) V.potential) z = mollify (smoothingKernel n) V.q z := by
  have hpot : LocallyIntegrable V.potential volume := by
    apply (hr.mul_continuous (g := fun w : SpaceTime => ‖w.2‖) continuous_snd.norm).congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with w hw
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)
  exact mollify_weak_gradient (I := univ) MeasurableSet.univ V (by simpa only [Measure.restrict_univ] using hv)
    hpot hq (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 z (fun _ _ => trivial)

theorem weighted_mollified_gradient {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hf : sourceNorm (volume.restrict I) U.kinetic ≠ ⊤)
    (n : ℕ) (z : SpaceTime) : spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential)) z =
      mollify (smoothingKernel n) (extendTime I U.q) z := by
  let V := U.extend I
  have hv : V.Sobolev volume := hU.extend_time hI
  have hkin : sourceNorm volume V.kinetic < ⊤ := by
    rw [show V.kinetic = _ from extend_kinetic U I,extendTime,sourceNorm_time_indicator I hI]
    exact hf.lt_top
  have hr : LocallyIntegrable V.radial volume := locallyIntegrable_of_sourceNorm hv.radial_meas
    (((sourceNorm_le_real volume (fun w => (V.components_le_size w).2.2)).trans hv.weighted_bound).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hkin)).ne
  have hq := locallyIntegrable_of_sourceNorm hv.q_meas ((sourceNorm_le_real volume V.q_le_kinetic).trans_lt hkin).ne
  exact hv.mollify_gradient_of_radial hr hq n z

/-- The two errors in the manuscript's weighted forcing term, with the actual spatial derivative of
the mollified Sobolev potential. Time extension is zero on the complement of the original slab. -/
theorem weighted_source_errors_zero {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hf : sourceNorm (volume.restrict I) U.kinetic ≠ ⊤) :
    Tendsto (fun n => sourceNorm (volume.restrict I) (mollify (smoothingKernel n) (extendTime I U.p)-U.p) +
      sourceNorm (volume.restrict I) (spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential))-U.q))
      atTop (𝓝 0) := by
  have he (n : ℕ) : spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential)) =
      mollify (smoothingKernel n) (extendTime I U.q) := funext (weighted_mollified_gradient hI hU hf n)
  simp_rw [he]
  simpa only [add_zero] using (extendTime_sourceNorm_zero hI hU.p_meas
    ((sourceNorm_le_real _ U.p_le_kinetic).trans_lt hf.lt_top).ne).add
    (extendTime_sourceNorm_zero hI hU.q_meas ((sourceNorm_le_real _ U.q_le_kinetic).trans_lt hf.lt_top).ne)

end ChaplyginBlowup.Acoustic
