import ChaplyginBlowup.AcousticMollifiedForcing
import ChaplyginBlowup.FriedrichsLimit
import ChaplyginBlowup.LocalSourceNorm

/-! For a bounded Lipschitz background, spatial derivatives of the flux commutators tend to zero in the ordinary source norm on the whole space. -/
noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem divergence_spatial_eq {V : SpaceTime → Space} {z : SpaceTime} (h : DifferentiableAt ℝ V z) :
    divergence (fun x => V (z.1,x)) z.2 = ∑ i : Fin 3, fderiv ℝ V z (0,axis i) i := by
  obtain ⟨t,x⟩ := z
  have hs : HasFDerivAt (fun y => V (t,y)) ((fderiv ℝ V (t,x)).comp (inr ℝ ℝ Space)) x :=
    h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [divergence, hs.fderiv]
  rfl

theorem contDiff_spatialDivergence {V : SpaceTime → Space} {k m : WithTop ℕ∞}
    (hV : ContDiff ℝ k V) (hkm : m + 1 ≤ k) :
    ContDiff ℝ m (fun z : SpaceTime => divergence (fun y => V (z.1,y)) z.2) := by
  have hk : k ≠ 0 := by
    have hone : (1 : WithTop ℕ∞) ≤ m + 1 := by simpa only [zero_add] using add_le_add_left (show 0 ≤ m from zero_le) 1
    exact (zero_lt_one.trans_le (hone.trans hkm)).ne'
  simp_rw [fun z => divergence_spatial_eq (hV.differentiable hk z)]
  apply ContDiff.sum
  intro i _
  exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    ((hV.fderiv_right hkm).clm_apply contDiff_const)

private theorem ordinary_vanish_on_finite_time {E : Type*} [NormedAddCommGroup E]
    {τ : Measure ℝ} [IsFiniteMeasure τ] (hτ : τ ≤ volume)
    {F : ℕ → SpaceTime → E} (hm : ∀ n, Continuous (F n))
    (hF : Tendsto (fun n => eLpNorm (F n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ordinaryNorm τ (F n)) atTop (𝓝 0) := by
  apply mixed_l1l2_vanish (F := F) (μ := volume)
    (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF (Eventually.of_forall fun _ => bot_le)
  exact Eventually.of_forall fun n => eLpNorm_mono_measure _ (Measure.prod_mono hτ le_rfl)

/-- For an energy field in spacetime L², both source errors converge to zero in L¹ₜL²ₓ on the whole space. -/
theorem acoustic_global_flux_errors_l1l2_zero (U : Variables ℝ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {τ : Measure ℝ} [IsFiniteMeasure τ] (hτ : τ ≤ volume)
    (hc : ContDiff ℝ 1 c) (hnc : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hU : MemLp (fun z => (U.p z,U.q z)) 2 volume)
    {Lv Ls : ℝ≥0} {Mv Ms : ℝ}
    (hLv : LipschitzWith Lv (fun z => vectorFluxMap (c z) (v z)))
    (hLs : LipschitzWith Ls (fun z => scalarFluxMap (c z) (v z)))
    (hMv : ∀ z, ‖vectorFluxMap (c z) (v z)‖ ≤ Mv)
    (hMs : ∀ z, ‖scalarFluxMap (c z) (v z)‖ ≤ Ms) :
    Tendsto (fun n => ordinaryNorm τ (vectorFluxErrorDiv (smoothingKernel n) c v U)) atTop (𝓝 0) ∧
      Tendsto (fun n => ordinaryNorm τ (spatialGradient (scalarFluxError (smoothingKernel n) c v U))) atTop (𝓝 0) := by
  have hAv := vectorFluxMap_contDiff hc hnc hv
  have hAs := scalarFluxMap_contDiff hc hv
  have hloc := hU.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hvpos : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hspos : 0 ≤ Ms := (norm_nonneg _).trans (hMs 0)
  have hV (n : ℕ) : ContDiff ℝ 1 (vectorFluxError (smoothingKernel n) c v U) :=
    mollificationError_contDiff (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1
      (by simp) hAv hloc ((field_action_memLp hAv.continuous hU hvpos hMv).locallyIntegrable (by norm_num))
  have hS (n : ℕ) : ContDiff ℝ 1 (scalarFluxError (smoothingKernel n) c v U) :=
    mollificationError_contDiff (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1
      (by simp) hAs hloc ((field_action_memLp hAs.continuous hU hspos hMs).locallyIntegrable (by norm_num))
  constructor
  · apply ordinary_vanish_on_finite_time hτ
      (F := fun n => vectorFluxErrorDiv (smoothingKernel n) c v U)
      (fun n => (contDiff_spatialDivergence (m := 0) (hV n) (by norm_num)).continuous)
    apply l2_zero_of_finite_bound _ (fun i n z => fderiv ℝ (vectorFluxError (smoothingKernel n) c v U) z (0,axis i))
      (fun i => friedrichs_l2_zero hAv hLv hvpos hMv hU (0,axis i))
    exact Eventually.of_forall fun n =>
      ⟨fun i => (((hV n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable,
        Eventually.of_forall fun z => divergence_spatial_bound ((hV n).differentiable one_ne_zero z)⟩
  · apply ordinary_vanish_on_finite_time hτ
      (F := fun n => spatialGradient (scalarFluxError (smoothingKernel n) c v U))
      (fun n => by
        unfold spatialGradient
        exact (ContinuousLinearMap.continuous _).comp ((hS n).continuous_fderiv one_ne_zero))
    apply l2_zero_of_finite_bound _ (fun i n z => fderiv ℝ (scalarFluxError (smoothingKernel n) c v U) z (0,axis i))
      (fun i => friedrichs_l2_zero hAs hLs hspos hMs hU (0,axis i))
    exact Eventually.of_forall fun n =>
      ⟨fun i => (((hS n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable,
        Eventually.of_forall fun z => spatialGradient_axes_bound ((hS n).differentiable one_ne_zero z)⟩

end ChaplyginBlowup.Acoustic
