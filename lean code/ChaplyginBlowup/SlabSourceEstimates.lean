import ChaplyginBlowup.SlabOrdinarySource

/-! Approximate the ordinary and weighted sources at the same scale, measuring each error in the original two-component norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

def sourceError (I : Set ℝ) (n : ℕ) (U : Variables ℝ) : Variables ℝ :=
  ⟨mollify (smoothingKernel n) (extendTime I U.p)-U.p,
    spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential))-U.q,
    mollify (smoothingKernel n) (extendTime I U.potential)-U.potential⟩

private theorem mollify_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume) : StronglyMeasurable (mollify (smoothingKernel n) u) := by
  rw [mollify_congr_ae _ hm.ae_eq_mk]
  let F (z : SpaceTime × SpaceTime) := smoothingKernel n (z.1-z.2) • (hm.mk u) z.2
  have m : StronglyMeasurable F := (((smoothingKernel_properties n).1.continuous.comp
    (continuous_fst.sub continuous_snd)).stronglyMeasurable).smul (hm.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact m.integral_prod_right' (ν := (volume : Measure SpaceTime))

private theorem error_meas {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ} (hU : U.Sobolev (volume.restrict I))
    (n : ℕ) (hg : spatialGradient (mollify (smoothingKernel n) (extendTime I U.potential)) =
      mollify (smoothingKernel n) (extendTime I U.q)) :
    AEStronglyMeasurable (sourceError I n U).p ((volume.restrict I).prod volume) ∧
      AEStronglyMeasurable (sourceError I n U).q ((volume.restrict I).prod volume) := by
  constructor
  · exact (mollify_meas n (extendTime_meas hI hU.p_meas)).aestronglyMeasurable.sub hU.p_meas
  · change AEStronglyMeasurable (_-U.q) _
    rw [hg]
    exact (mollify_meas n (extendTime_meas hI hU.q_meas)).aestronglyMeasurable.sub hU.q_meas

private theorem l2_components {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : X → ℝ} {q : X → Space} {g : X → ℝ} (h : ∀ x, ‖g x‖ ≤ ‖p x‖+‖q x‖)
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) :
    eLpNorm g 2 μ ≤ eLpNorm p 2 μ + eLpNorm q 2 μ := by
  apply (eLpNorm_mono_real h).trans
  have hadd : eLpNorm ((fun x => ‖p x‖) + (fun x => ‖q x‖)) 2 μ ≤
      eLpNorm p 2 μ + eLpNorm q 2 μ := by
    simpa only [eLpNorm_norm] using
      (eLpNorm_add_le hp.norm hq.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact hadd

private theorem kinetic_components (V : Variables ℝ) (w : SpaceTime) :
    ‖V.kinetic w‖ ≤ ‖V.p w‖+‖V.q w‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ V.kinetic w from Real.sqrt_nonneg _)]
  exact V.kinetic_le_components w

private theorem weighted_components (τ : Measure ℝ) (V : Variables ℝ)
    (hp : AEStronglyMeasurable V.p (τ.prod volume)) (hq : AEStronglyMeasurable V.q (τ.prod volume)) :
    sourceNorm τ V.kinetic ≤ sourceNorm τ V.p + sourceNorm τ V.q := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← mul_add]
  exact mul_le_mul_right (l2_components _ (kinetic_components V) hp.restrict hq.restrict) _

theorem ordinary_kinetic_components_le (τ : Measure ℝ) [SFinite τ] (V : Variables ℝ)
    (hp : AEStronglyMeasurable V.p (τ.prod volume)) (hq : AEStronglyMeasurable V.q (τ.prod volume)) :
    ordinaryNorm τ V.kinetic ≤ ordinaryNorm τ V.p+ordinaryNorm τ V.q := by
  have m : AEMeasurable (fun t => eLpNorm (fun x => V.p (t,x)) 2 volume) τ := by
    have e (t : ℝ) : eLpNorm (fun x => V.p (t,x)) 2 volume = (∫⁻ x, ‖V.p (t,x)‖ₑ^2)^((2:ℝ)⁻¹) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    simp_rw [e]
    exact ((hp.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := volume)).pow_const _
  unfold ordinaryNorm
  rw [← lintegral_add_left' m _]
  apply lintegral_mono_ae
  filter_upwards [hp.prodMk_left,hq.prodMk_left] with t hpt hqt
  exact l2_components volume (fun x => kinetic_components V (t,x)) hpt hqt

theorem mixed_source_errors_zero {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    (hI : MeasurableSet I) {U W : Variables ℝ} (hU : U.Sobolev (volume.restrict I)) (hW : W.Sobolev (volume.restrict I))
    (ho : ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤) (hw : sourceNorm (volume.restrict I) W.kinetic ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm (volume.restrict I) (sourceError I n U).kinetic +
      sourceNorm (volume.restrict I) (sourceError I n W).kinetic) atTop (𝓝 0) := by
  have hl := (ordinary_source_errors_zero hI hU ho).add (weighted_source_errors_zero hI hW hw)
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (Eventually.of_forall fun _ => bot_le)
  refine Eventually.of_forall fun n => ?_
  have ⟨m₁,m₂⟩ := error_meas hI hU n (funext (ordinary_mollified_gradient hI hU ho n))
  have ⟨m₃,m₄⟩ := error_meas hI hW n (funext (weighted_mollified_gradient hI hW hw n))
  exact add_le_add (ordinary_kinetic_components_le _ _ m₁ m₂) (weighted_components _ _ m₃ m₄)

end ChaplyginBlowup.Acoustic
