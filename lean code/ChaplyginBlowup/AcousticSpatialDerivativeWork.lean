import ChaplyginBlowup.AcousticSpatialConvolutionWork

/-! Actual derivatives of the convolved rates paired with the compact
continuous factors in the momentum and energy work. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz Newtonian

private theorem cutoffKernel_bounded (κ : ScalarTest) :
    ∃ M : ℝ, ∀ x, ‖κ x‖ ≤ M := by
  obtain ⟨M,hM⟩ := κ.hasCompactSupport.isCompact.exists_bound_of_continuousOn κ.contDiff.continuous.continuousOn
  refine ⟨max 0 M,fun x => ?_⟩
  by_cases hx : x ∈ tsupport (κ : Space → ℝ)
  · exact (hM x hx).trans (le_max_right _ _)
  · have hz : κ x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    rw [hz,norm_zero]
    exact le_max_left _ _

/-- Pairing a fixed convolved source rate with a bounded factor supported
on one compact spatial window uses only the original joint L¹ rate. -/
theorem integrable_mul_spatialConvolution {τ : Measure ℝ} [SFinite τ]
    (κ : ScalarTest) {F V : SpaceTime → ℝ} (hF : Integrable F (τ.prod volume))
    {S : Set Space} (hS : IsCompact S) {C : ℝ} (hC : 0 ≤ C)
    (hV : AEStronglyMeasurable V (τ.prod volume))
    (hBound : ∀ᵐ z ∂τ.prod volume, ‖V z‖ ≤ C * S.indicator (fun _ : Space => (1:ℝ)) z.2) :
    Integrable (fun z : SpaceTime => V z * spatialConvolution κ (fun y => F (z.1,y)) z.2)
      (τ.prod volume) := by
  obtain ⟨M,hM⟩ := cutoffKernel_bounded κ
  apply integrable_spatialConvolution_work κ hF hS hM hC
    (hV.mul (aestronglyMeasurable_spatialConvolution_slices κ hF.aestronglyMeasurable))
  filter_upwards [hBound] with z hz
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- The physical spatial derivative of the actual convolved potential rate
in one coordinate, tested against a bounded compactly supported factor. -/
theorem integrable_mul_gradient_spatialConvolution {τ : Measure ℝ} [SFinite τ]
    (κ : ScalarTest) {F V : SpaceTime → ℝ} (hF : Integrable F (τ.prod volume))
    {S : Set Space} (hS : IsCompact S) {C : ℝ} (hC : 0 ≤ C)
    (hV : AEStronglyMeasurable V (τ.prod volume))
    (hBound : ∀ᵐ z ∂τ.prod volume, ‖V z‖ ≤ C * S.indicator (fun _ : Space => (1:ℝ)) z.2)
    (i : Fin 3) :
    Integrable (fun z : SpaceTime => V z * gradient (spatialConvolution κ (fun y => F (z.1,y))) z.2 i)
      (τ.prod volume) := by
  apply (integrable_mul_spatialConvolution (coordinateTest κ i) hF hS hC hV hBound).congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hF.prod_right_ae]
    with z hz
  apply congrArg (V z * ·)
  rw [← inner_axis,inner_gradient_left,spatialConvolution_fderiv_of_locallyIntegrable κ hz.locallyIntegrable]
  rfl

/-- The physical divergence of the actual convolved pressure flux retains
all three coordinates, each estimated by the corresponding kernel derivative. -/
theorem integrable_mul_divergence_spatialConvolution {τ : Measure ℝ} [SFinite τ]
    (κ : ScalarTest) {F : SpaceTime → Space} {V : SpaceTime → ℝ} (hF : Integrable F (τ.prod volume))
    {S : Set Space} (hS : IsCompact S) {C : ℝ} (hC : 0 ≤ C)
    (hV : AEStronglyMeasurable V (τ.prod volume))
    (hBound : ∀ᵐ z ∂τ.prod volume, ‖V z‖ ≤ C * S.indicator (fun _ : Space => (1:ℝ)) z.2) :
    Integrable (fun z : SpaceTime => V z * divergence (spatialConvolution κ (fun y => F (z.1,y))) z.2)
      (τ.prod volume) := by
  let L (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let g (i : Fin 3) (z : SpaceTime) := V z * spatialConvolution (coordinateTest κ i) (fun y => F (z.1,y) i) z.2
  have hg (i : Fin 3) : Integrable (g i) (τ.prod volume) :=
    integrable_mul_spatialConvolution (coordinateTest κ i) ((L i).integrable_comp hF) hS hC hV hBound
  apply (integrable_finsetSum Finset.univ (fun i _ => hg i)).congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hF.prod_right_ae]
    with z hz
  have hD (i : Fin 3) : fderiv ℝ (spatialConvolution κ (fun y => F (z.1,y))) z.2 (axis i) i =
      spatialConvolution (coordinateTest κ i) (fun y => F (z.1,y) i) z.2 := by
    rw [spatialConvolution_fderiv_of_locallyIntegrable κ hz.locallyIntegrable]
    let k (y : Space) := coordinateTest κ i (z.2-y)
    have hki : Integrable (fun y => k y • F (z.1,y)) volume := by
      obtain ⟨M,hM⟩ := cutoffKernel_bounded (coordinateTest κ i)
      apply (hz.norm.const_mul M).mono'
        (((coordinateTest κ i).contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hz.aestronglyMeasurable)
      filter_upwards with y
      change ‖k y • F (z.1,y)‖ ≤ M * ‖F (z.1,y)‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    exact (((L i).integral_comp_comm hki).symm)
  simp only [divergence,hD,Finset.mul_sum,g]

end ChaplyginBlowup.Acoustic
