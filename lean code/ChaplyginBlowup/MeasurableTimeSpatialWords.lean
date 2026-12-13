import ChaplyginBlowup.AcousticFiniteDensityCoefficients

/-! Measurability of spatial words of the actual time-dependent coefficients.
Only differentiability of the spatial slices is used. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
private theorem measurable_spatialWord_of_measurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {A : SpaceTime → E} (hA : Measurable A)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Space => A (t,x))) (l : List Space) :
    Measurable (fun z : SpaceTime => orderedDerivative l (fun x => A (z.1,x)) z.2) := by
  induction l with
  | nil => exact hA
  | cons e l ih =>
    let F (z : SpaceTime) := orderedDerivative l (fun x => A (z.1,x)) z.2
    let Q (n : ℕ) (z : SpaceTime) := (differenceStep n)⁻¹ •
      (F (z.1,(differenceStep n) • e+z.2)-F z)
    have hQ (n : ℕ) : Measurable (Q n) := by
      have hShift : Continuous (fun z : SpaceTime => (z.1,(differenceStep n) • e+z.2)) :=
        continuous_fst.prodMk (continuous_const.add continuous_snd)
      exact measurable_const.smul ((ih.comp hShift.measurable).sub ih)
    refine measurable_of_tendsto_metrizable hQ (tendsto_pi_nhds.2 ?_)
    rintro ⟨t,x⟩
    have hFt : ContDiff ℝ ∞ (fun y : Space => F (t,y)) := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hSmooth t).contDiffOn)
    have hi : HasDerivAt (fun h : ℝ => h • e+x) e 0 := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).add_const x)
    have hDiff : DifferentiableAt ℝ (fun y : Space => F (t,y)) ((0:ℝ) • e+x) :=
      hFt.differentiable (by simp) _
    have hF := hDiff.hasFDerivAt.comp_hasDerivAt (0:ℝ) hi
    have hLim : Tendsto (fun h : ℝ => h⁻¹ • (F (t,h • e+x)-F (t,x))) (𝓝[≠] (0:ℝ))
        (𝓝 (fderiv ℝ (fun y : Space => F (t,y)) x e)) := by
      simpa only [zero_smul,zero_add,Function.comp_def] using hF.tendsto_slope_zero
    have hSeq : Tendsto differenceStep atTop (𝓝[≠] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => (differenceStep_pos n).ne'⟩
    exact hLim.comp hSeq

/-- The spatial word of a measurable field remains measurable when its
spatial slices are smooth. This uses spatial difference quotients only. -/
theorem stronglyMeasurable_spatialWord_of_measurable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : SpaceTime → E} (hA : Measurable A)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Space => A (t,x))) (l : List Space) :
    StronglyMeasurable (fun z : SpaceTime => orderedDerivative l (fun x => A (z.1,x)) z.2) :=
  (measurable_spatialWord_of_measurable hA hSmooth l).stronglyMeasurable

theorem aestronglyMeasurable_spatialWord_on_timeCylinder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {T : ℝ} {A : SpaceTime → E}
    (hA : ContinuousOn A (Ioo (0:ℝ) T ×ˢ (univ : Set Space)))
    (hSmooth : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => A (t,x))) (l : List Space) :
    AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (fun x => A (z.1,x)) z.2)
      ((timeMeasure T).prod (volume : Measure Space)) := by
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : MeasurableSet O := measurableSet_Ioo.prod MeasurableSet.univ
  let B : SpaceTime → E := O.piecewise A 0
  have hB : Measurable B := hA.measurable_piecewise continuousOn_const hO
  have hSlice (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => B (t,x)) := by
    by_cases ht : t ∈ Ioo (0:ℝ) T
    · have he : (fun x => B (t,x)) = fun x => A (t,x) :=
        funext fun x => piecewise_eq_of_mem _ _ _ ⟨ht,mem_univ x⟩
      rw [he]
      exact hSmooth t ht
    · have he : (fun x : Space => B (t,x)) = 0 :=
        funext fun x => piecewise_eq_of_notMem _ _ _ (fun hz => ht hz.1)
      rw [he]
      exact contDiff_const
  have hIn : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), z ∈ O :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)).mono fun z hz => ⟨hz,mem_univ z.2⟩
  apply (measurable_spatialWord_of_measurable hB hSlice l).aestronglyMeasurable.congr
  filter_upwards [hIn] with z hz
  have he : (fun x : Space => B (z.1,x)) = fun x => A (z.1,x) :=
    funext fun x => piecewise_eq_of_mem _ _ _ ⟨hz.1,mem_univ x⟩
  rw [he]

end ChaplyginBlowup.Acoustic
