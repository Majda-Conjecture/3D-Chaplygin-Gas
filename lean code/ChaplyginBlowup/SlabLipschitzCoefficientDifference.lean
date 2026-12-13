import ChaplyginBlowup.SlabJointCoefficientLimit
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Spatial differentiation of time-measurable, Lipschitz coefficient sections. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

private theorem slabLabelQuotient_norm_le {A : SpaceTime → Space →L[ℝ] Space}
    {C : ℝ≥0} {t : ℝ} (hA : LipschitzWith C (fun a : Space => A (t,a)))
    (e : Space) {h : ℝ} (hh : h ≠ 0) (a : Space) :
    ‖slabLabelCoefficientQuotient A e h (t,a)‖ ≤ C * ‖e‖ := by
  have hLip := hA.dist_le_mul (h • e + a) a
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_right,norm_smul] at hLip
  change ‖h⁻¹ • (A (t,h • e + a) - A (t,a))‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖h⁻¹‖ * (C * (‖h‖ * ‖e‖)) := mul_le_mul_of_nonneg_left hLip (norm_nonneg _)
    _ = _ := by
      rw [norm_inv,Real.norm_eq_abs]
      field_simp [abs_ne_zero.mpr hh]

private theorem slabLabelQuotient_tendsto_of_differentiableAt {A : SpaceTime → Space →L[ℝ] Space}
    (t : ℝ) (a e : Space) (hA : DifferentiableAt ℝ (fun x : Space => A (t,x)) a) :
    Tendsto (fun n => slabLabelCoefficientQuotient A e (differenceStep n) (t,a)) atTop
      (𝓝 (fderiv ℝ (fun x : Space => A (t,x)) a e)) := by
  have hi : HasDerivAt (fun h : ℝ => h • e + a) e 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).add_const a)
  have hA' : DifferentiableAt ℝ (fun x : Space => A (t,x)) (((0 : ℝ) • e) + a) := by
    simpa only [zero_smul,zero_add] using hA
  have hF := hA'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  have h : Tendsto (fun h : ℝ => slabLabelCoefficientQuotient A e h (t,a)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ (fun x : Space => A (t,x)) a e)) := by
    simpa only [slabLabelCoefficientQuotient,zero_add,zero_smul,Function.comp_def] using hF.tendsto_slope_zero
  have hSeq : Tendsto differenceStep atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (differenceStep_pos n).ne'⟩
  exact h.comp hSeq

set_option maxHeartbeats 3700000 in
/-- No time derivative is needed to obtain the strong spatial-commutator
limit for Lipschitz coefficients with measurable joint representatives. -/
theorem slabLipschitzCoefficient_commutator_bounds {T : ℝ} {A B : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (hAm : StronglyMeasurable A)
    (hBm : StronglyMeasurable B) {C : ℝ≥0}
    (hLip : ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun a : Space => A (t,a)))
    (e : Space)
    (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      B (t,a) = fderiv ℝ (fun x : Space => A (t,x)) a e) :
    ∃ hB : MemLp B ∞ (labelSlabMeasure T), ∀ u : spaceFirstL2 T,
      (∀ h ∈ Ioc (0 : ℝ) 1,
        ‖spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hA) u‖ ≤ (C * ‖e‖) * ‖u‖) ∧
      Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) (spaceFirstSlabMultiplier hA) u)
        atTop (𝓝 (spaceFirstSlabMultiplier hB u)) := by
  let _ : MeasurableSpace (Space →L[ℝ] Space) := borel _
  let _ : BorelSpace (Space →L[ℝ] Space) := ⟨rfl⟩
  have hM (h : ℝ) : Measurable (slabLabelCoefficientQuotient A e h) := by
    change Measurable ((fun _ : SpaceTime => h⁻¹) • ((A ∘ translateLabel (h • e)) - A))
    exact (measurable_const : Measurable (fun _ : SpaceTime => h⁻¹)).smul
      ((hAm.measurable.comp (measurePreserving_translateLabel T (h • e)).measurable).sub hAm.measurable)
  have hQ (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖slabLabelCoefficientQuotient A e h z‖ ≤ C * ‖e‖ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hM h).norm measurable_const)).mpr
    filter_upwards [hLip] with t ht
    exact Eventually.of_forall (slabLabelQuotient_norm_le ht e hh.1.ne')
  have hLim : ∀ᵐ z ∂labelSlabMeasure T, Tendsto
      (fun n => slabLabelCoefficientQuotient A e (differenceStep n) z) atTop (𝓝 (B z)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (l := atTop)
      (fun n => hM (differenceStep n)) hBm.measurable)).mpr
    filter_upwards [hLip,hRep] with t hLt hRt
    filter_upwards [hLt.ae_differentiableAt (μ := (volume : Measure Space)),hRt] with a hda har
    rw [har]
    exact slabLabelQuotient_tendsto_of_differentiableAt t a e hda
  have hBd : ∀ᵐ z ∂labelSlabMeasure T, ‖B z‖ ≤ C * ‖e‖ := by
    have hAll := ae_all_iff.mpr fun n => hQ (differenceStep n) ⟨differenceStep_pos n,differenceStep_le_one n⟩
    filter_upwards [hLim,hAll] with z hL hB
    exact le_of_tendsto hL.norm (Eventually.of_forall hB)
  have hB := memLp_top_of_bound hBm.aestronglyMeasurable _ hBd
  exact ⟨hB,slabLabelCoefficient_commutator_bounds hA hB e (by positivity) hQ hBd hLim⟩

end ChaplyginBlowup.TimeSobolev
