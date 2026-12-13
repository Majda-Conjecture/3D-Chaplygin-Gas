import ChaplyginBlowup.JacobiSlabOperators
import ChaplyginBlowup.AcousticWeightedForces

/-! The two drift coefficients in the weighted Jacobi margin are measured
on the physical slab, using the induced norm on the velocity derivative. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- The drift and its product with the physical velocity derivative admit their
actual essential suprema as almost-everywhere upper bounds. -/
theorem jacobiDrift_ae_le_slab_norms {T a R V K : ℝ} (hR : 0 < R)
    {U : Set SpaceTime} (hU : IsOpen U) {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ 2 v U) (hSlab : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hV : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ V)
    (hK : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K) :
    let μ := slabVolume T
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    let A (z : SpaceTime) := β z • velocityJacobian v z
    (∀ᵐ z ∂μ, |β z| ≤ lpNorm β ⊤ μ) ∧ (∀ᵐ z ∂μ, ‖A z‖ ≤ lpNorm A ⊤ μ) := by
  intro μ β A
  have hS : MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hg : Continuous (fun z : SpaceTime => conjugatingLogGradient a R z.2) :=
    (conjugatingLogGradient_contDiff a hR).continuous.comp continuous_snd
  have hβc : ContinuousOn β (Ioo 0 T ×ˢ (univ : Set Space)) :=
    (hv.continuousOn.mono hSlab).inner (𝕜 := ℝ) hg.continuousOn
  have hAc : ContinuousOn A (Ioo 0 T ×ˢ (univ : Set Space)) :=
    hβc.smul ((velocityJacobian_contDiffOn_one_of_two hU hv).continuousOn.mono hSlab)
  have hg₀ : 0 ≤ |a|/(2*R) := by positivity
  have hb : ∀ᵐ z ∂μ, |β z| ≤ V*(|a|/(2*R)) := by
    filter_upwards [hV] with z hz
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (conjugatingWeight_log_gradient_bounds a hR z.2).1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hz hg₀))
  have hβm : MemLp β ⊤ μ := memLp_top_of_bound (hβc.aestronglyMeasurable hS) _ hb
  have hAm : MemLp A ⊤ μ := by
    apply memLp_top_of_bound (hAc.aestronglyMeasurable hS) (V*(|a|/(2*R))*K)
    filter_upwards [hK,hb] with z hKz hbz
    change ‖β z • velocityJacobian v z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hbz hKz (norm_nonneg _) ((abs_nonneg _).trans hbz)
  exact ⟨ae_le_lpNorm_exponent_top hβm,ae_le_lpNorm_exponent_top hAm⟩

end ChaplyginBlowup.Acoustic
