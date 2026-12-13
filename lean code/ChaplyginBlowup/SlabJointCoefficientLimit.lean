import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.SpatialDifferenceDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong commutator limits with a measurable time parameter. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

set_option maxHeartbeats 3400000 in
/-- Uniform bounds and pointwise spatial difference limits on the joint
fields give strong commutator limits on all actual slab vectors. -/
theorem slabLabelCoefficient_commutator_bounds {T : ℝ}
    {A B : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (hB : MemLp B ∞ (labelSlabMeasure T))
    (e : Space) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ h ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z ∂labelSlabMeasure T, ‖slabLabelCoefficientQuotient A e h z‖ ≤ C)
    (hBd : ∀ᵐ z ∂labelSlabMeasure T, ‖B z‖ ≤ C)
    (hLim : ∀ᵐ z ∂labelSlabMeasure T, Tendsto
      (fun n => slabLabelCoefficientQuotient A e (differenceStep n) z) atTop (𝓝 (B z)))
    (u : spaceFirstL2 T) :
    (∀ h ∈ Ioc (0 : ℝ) 1, ‖spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hA) u‖ ≤ C * ‖u‖) ∧
    Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) (spaceFirstSlabMultiplier hA) u) atTop
      (𝓝 (spaceFirstSlabMultiplier hB u)) := by
  obtain ⟨f,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
  let E := spaceFirstSlabEquiv T
  have hNorm (h : ℝ) : ‖jointSlabSpatialTranslate (h • e) f‖ = ‖f‖ :=
    Lp.norm_compMeasurePreserving f (measurePreserving_translateLabel T (h • e))
  constructor
  · intro h hh
    rw [slabLabelCoefficientCommutator_eq hA e h f,E.norm_map,E.norm_map,← hNorm h]
    exact (boundedL2Multiplier (memLp_slabLabelCoefficientQuotient hA e h)).le_of_opNorm_le
      (boundedL2Multiplier_norm_le _ hC (hQ h hh)) _
  · let hQn (n : ℕ) := memLp_slabLabelCoefficientQuotient hA e (differenceStep n)
    let Q (n : ℕ) := boundedL2Multiplier (hQn n)
    let v (n : ℕ) := jointSlabSpatialTranslate (differenceStep n • e) f
    have hQbd (n : ℕ) :=
      hQ (differenceStep n) ⟨differenceStep_pos n,differenceStep_le_one n⟩
    have hQLim : Tendsto (fun n => Q n f) atTop (𝓝 (boundedL2Multiplier hB f)) :=
      tendsto_boundedL2Multiplier_of_ae hQn hB hC hQbd hBd hLim f
    have hZero : jointSlabSpatialTranslate (0 : Space) f = f := by
      apply Lp.ext
      filter_upwards [jointSlabSpatialTranslate_ae 0 f] with z hz
      simpa only [zero_add,Prod.eta] using hz
    have hv : Tendsto v atTop (𝓝 f) := by
      have hStep : Tendsto differenceStep atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hE : Tendsto (fun n => differenceStep n • e) atTop (𝓝 (0 : Space)) := by
        simpa only [zero_smul] using hStep.smul_const e
      simpa only [v,hZero,Function.comp_def] using ((continuous_jointSlabSpatialTranslate f).tendsto 0).comp hE
    have hErr : Tendsto (fun n => Q n (v n) - Q n f) atTop (𝓝 (0 : SlabFields T)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      refine squeeze_zero (g := fun n => C * ‖v n - f‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · rw [← map_sub]
        exact (Q n).le_of_opNorm_le (boundedL2Multiplier_norm_le _ hC (hQbd n)) _
      · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C
    have h := hErr.add hQLim
    simp only [sub_add_cancel,zero_add] at h
    have he : Tendsto (fun n => E (Q n (v n))) atTop (𝓝 (E (boundedL2Multiplier hB f))) :=
      (E.continuous.tendsto _).comp h
    rw [spaceFirstSlabMultiplier_apply]
    exact he.congr' (Eventually.of_forall fun n => (slabLabelCoefficientCommutator_eq hA e
      (differenceStep n) f).symm)

end ChaplyginBlowup.TimeSobolev
