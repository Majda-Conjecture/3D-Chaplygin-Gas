import ChaplyginBlowup.OrdinaryMollification
import ChaplyginBlowup.SlabWeightedSource

/-! The ordinary source and the two-component norms of both sources on the time interval. Compute the gradient by differentiating the mollified potential. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem ordinaryNorm_time_indicator {E : Type*} [NormedAddCommGroup E] (I : Set ℝ) (hI : MeasurableSet I)
    (u : SpaceTime → E) : ordinaryNorm volume (extendTime I u) = ordinaryNorm (volume.restrict I) u := by
  unfold ordinaryNorm
  rw [← lintegral_indicator hI]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ I <;> simp [extendTime,ht]

theorem extendTime_ordinary_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)] (hI : MeasurableSet I) {u : SpaceTime → E}
    (hm : AEStronglyMeasurable u ((volume.restrict I).prod volume)) (hf : ordinaryNorm (volume.restrict I) u ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm (volume.restrict I) (mollify (smoothingKernel n) (extendTime I u)-u)) atTop (𝓝 0) := by
  have h := mollify_ordinary_on I (extendTime_meas hI hm) (by rwa [ordinaryNorm_time_indicator I hI])
  apply h.congr
  intro n
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hI] with t ht
  simp [extendTime,ht]

private theorem ordinary_le_real {E : Type*} [NormedAddCommGroup E] (τ : Measure ℝ)
    {u : SpaceTime → E} {v : SpaceTime → ℝ} (h : ∀ z, ‖u z‖ ≤ v z) : ordinaryNorm τ u ≤ ordinaryNorm τ v :=
  lintegral_mono fun t => eLpNorm_mono_real (fun x => h (t,x))

theorem ordinary_mollified_gradient {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hf : ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤)
    (n : ℕ) (z : SpaceTime) : spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential)) z =
      mollify (smoothingKernel n) (extendTime I U.q) z := by
  let V := U.extend I
  have hv : V.Sobolev volume := hU.extend_time hI
  have hkin : ordinaryNorm volume V.kinetic < ⊤ := by
    rw [show V.kinetic = _ from extend_kinetic U I,ordinaryNorm_time_indicator I hI]
    exact hf.lt_top
  have hr := ordinary_locallyIntegrable hv.radial_meas
    (((ordinary_le_real volume (fun w => (V.components_le_size w).2.2)).trans hv.ordinary_bound).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hkin)).ne
  have hq := ordinary_locallyIntegrable hv.q_meas ((ordinary_le_real volume V.q_le_kinetic).trans_lt hkin).ne
  exact hv.mollify_gradient_of_radial hr hq n z

theorem ordinary_source_errors_zero {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    (hI : MeasurableSet I) {U : Variables ℝ} (hU : U.Sobolev (volume.restrict I))
    (hf : ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm (volume.restrict I) (mollify (smoothingKernel n) (extendTime I U.p)-U.p) +
      ordinaryNorm (volume.restrict I) (spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential))-U.q))
      atTop (𝓝 0) := by
  have he (n : ℕ) : spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential)) =
      mollify (smoothingKernel n) (extendTime I U.q) := funext (ordinary_mollified_gradient hI hU hf n)
  simp_rw [he]
  simpa only [add_zero] using (extendTime_ordinary_zero hI hU.p_meas
    ((ordinary_le_real _ U.p_le_kinetic).trans_lt hf.lt_top).ne).add
    (extendTime_ordinary_zero hI hU.q_meas ((ordinary_le_real _ U.q_le_kinetic).trans_lt hf.lt_top).ne)

end ChaplyginBlowup.Acoustic
