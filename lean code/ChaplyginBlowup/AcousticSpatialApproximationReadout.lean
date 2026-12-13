import ChaplyginBlowup.AcousticMollifiedTraceSupport
import ChaplyginBlowup.AcousticCompactWorkFactors
import ChaplyginBlowup.AcousticSourceWork
import ChaplyginBlowup.AcousticSmoothNorms

/-! The actual compact spatial approximations are Sobolev on the original
time window. Their energy work uses the original coefficient derivatives. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- On the original open time column, the L¹ time rate in the energy
identity is exactly the time component of the original joint derivative. -/
theorem closedSlab_timeSlice_deriv_ae_eq_fderiv {T : ℝ}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {u : SpaceTime → K}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ (univ : Set Space))) :
    ∀ᵐ t ∂timeMeasure T, ∀ x : Space, deriv (fun s => u (s,x)) t = fderiv ℝ u (t,x) (1,0) := by
  have hτ : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hτ] with t ht
  intro x
  have hN : Icc 0 T ×ˢ (univ : Set Space) ∈ 𝓝 (t,x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h := ((hu.differentiableOn (by simp)).differentiableAt hN).hasFDerivAt
  have h₁ : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h.comp_hasDerivAt t h₁).deriv

private theorem aestronglyMeasurable_on_timeSlab {K : Type*} [NormedAddCommGroup K]
    {T : ℝ} {f : SpaceTime → K}
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set Space))) :
    AEStronglyMeasurable f ((timeMeasure T).prod volume) := by
  have hμ : (volume : Measure SpaceTime).restrict (Ioc 0 T ×ˢ (univ : Set Space)) =
      (timeMeasure T).prod volume := by
    change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioc 0 T ×ˢ univ) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [← hμ]
  exact (hf.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
    (measurableSet_Ioc.prod MeasurableSet.univ)

set_option maxHeartbeats 1800000 in
/-- The ordinary and annular parts of the actual energy work are
measurable on the original slab with finite-time background. -/
theorem energyWork_aestronglyMeasurable_closedSlab {T : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    {U F : Variables ℝ} (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T)) :
    AEStronglyMeasurable (energyWork c v U F) ((timeMeasure T).prod volume) := by
  have hcm := aestronglyMeasurable_timeMeasure_prod_of_continuousOn hc
  have hvm := aestronglyMeasurable_on_timeSlab hv
  have hA : AEStronglyMeasurable (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) ((timeMeasure T).prod volume) :=
    (hcm.aemeasurable.inv.aestronglyMeasurable.smul hU.q_meas).sub (hU.p_meas.smul hvm)
  have hB : AEStronglyMeasurable (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)) ((timeMeasure T).prod volume) :=
    ((hcm.aemeasurable.pow_const 3).aestronglyMeasurable.mul hU.p_meas).sub (hvm.inner hU.q_meas)
  exact (hA.inner hF.q_meas).add (hB.mul hF.p_meas)


set_option maxHeartbeats 2800000 in
/-- The true first time derivatives in the finite background give a
measurable contribution to the energy work on the original slab. -/
theorem coefficientRate_aestronglyMeasurable_closedSlab {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T)) :
    AEStronglyMeasurable (fun z => coefficientRate (c z) (timePartial c z)
      (fderiv ℝ v z (1,0)) (U.q z) (U.p z)) ((timeMeasure T).prod volume) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let dc (z : SpaceTime) := fderivWithin ℝ c S z (1,0)
  let dv (z : SpaceTime) := fderivWithin ℝ v S z (1,0)
  have hDiff : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hdc : ContinuousOn dc S := (hc.continuousOn_fderivWithin hDiff (by simp)).clm_apply continuousOn_const
  have hdv : ContinuousOn dv S := (hv.continuousOn_fderivWithin hDiff (by simp)).clm_apply continuousOn_const
  have hC := (aestronglyMeasurable_on_timeSlab hc.continuousOn).aemeasurable
  have hDC := (aestronglyMeasurable_on_timeSlab hdc).aemeasurable
  have hDV := aestronglyMeasurable_on_timeSlab hdv
  have hP := hU.p_meas.aemeasurable
  have hQ := hU.q_meas.norm.aemeasurable
  have hW : AEMeasurable (fun z => coefficientRate (c z) (dc z) (dv z) (U.q z) (U.p z))
      ((timeMeasure T).prod volume) := by
    unfold coefficientRate
    exact aemeasurable_const.mul
      ((((hDC.div (hC.pow_const 2)).neg.mul (hQ.pow_const 2)).add
        (((aemeasurable_const.mul (hC.pow_const 2)).mul hDC).mul (hP.pow_const 2))).sub
          ((aemeasurable_const.mul hP).mul (hDV.inner hU.q_meas).aemeasurable))
  refine hW.aestronglyMeasurable.congr ?_
  have hτ : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := (volume : Measure Space))).ae hτ]
    with z hz
  have hN : S ∈ 𝓝 z := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  simp only [dc,dv,timePartial,fderivWithin_of_mem_nhds hN]

end ChaplyginBlowup.Acoustic
