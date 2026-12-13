import ChaplyginBlowup.AcousticSpatialConvolutionTrace
import ChaplyginBlowup.L2BochnerFubini

/-! Compact spatial convolution of the actual integrable rates on the
original time measure. The estimate is against their spatial L¹ sizes. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution Pointwise

namespace ChaplyginBlowup.Acoustic

open Helmholtz Newtonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed compact support works for every slice whose input vanishes
almost everywhere off the same compact set. -/
theorem tsupport_spatialConvolution_subset_of_ae_support (κ : ScalarTest)
    {S : Set Space} (hS : IsCompact S) {u : Space → E}
    (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0) :
    tsupport (spatialConvolution κ u) ⊆ tsupport (κ : Space → ℝ) + S := by
  let U := S.indicator u
  have hU : Function.support U ⊆ S := support_indicator_subset
  have hEq : U =ᵐ[volume] u := by
    filter_upwards [hu] with y hy
    by_cases h : y ∈ S
    · exact indicator_of_mem h u
    · exact (indicator_of_notMem h u).trans (hy h).symm
  have he : spatialConvolution κ u = spatialConvolution κ U := by
    funext x
    exact integral_congr_ae (hEq.mono fun y hy => congrArg (κ (x-y) • ·) hy.symm)
  rw [he]
  have hK : IsCompact (tsupport (κ : Space → ℝ)) := κ.hasCompactSupport
  apply closure_minimal _ (hK.add hS).isClosed
  exact (support_convolution_subset_swap (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip).trans
    (add_subset_add subset_closure hU)

/-- Joint measurability for the same pure spatial convolution, including
when its source is given only almost everywhere on the physical slab. -/
theorem aestronglyMeasurable_spatialConvolution_slices {τ : Measure ℝ} [SFinite τ]
    (κ : ScalarTest) {F : SpaceTime → E}
    (hF : AEStronglyMeasurable F (τ.prod volume)) :
    AEStronglyMeasurable (fun z : SpaceTime => spatialConvolution κ (fun y => F (z.1,y)) z.2)
      (τ.prod volume) := by
  let G := hF.mk F
  let B (p : SpaceTime × Space) := κ (p.1.2-p.2) • G (p.1.1,p.2)
  have hκ : Measurable (fun p : SpaceTime × Space => κ (p.1.2-p.2)) :=
    κ.contDiff.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hB : StronglyMeasurable B := hκ.stronglyMeasurable.smul
    (hF.stronglyMeasurable_mk.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine (hB.integral_prod_right' (ν := (volume : Measure Space))).aestronglyMeasurable.congr ?_
  have hSlices := Measure.ae_ae_eq_curry_of_prod hF.ae_eq_mk
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hSlices]
    with z hz
  exact integral_congr_ae (hz.mono fun y hy => congrArg (κ (z.2-y) • ·) hy.symm)

/-- Integrable work terms can contain the true convolved rate paired with a
bounded compactly supported test field. The input needs only joint L¹. -/
theorem integrable_spatialConvolution_work {τ : Measure ℝ} [SFinite τ]
    (κ : ScalarTest) {F : SpaceTime → E} (hF : Integrable F (τ.prod volume))
    {S : Set Space} (hS : IsCompact S) {M C : ℝ}
    (hM : ∀ x, ‖κ x‖ ≤ M) (hC : 0 ≤ C)
    {W : SpaceTime → ℝ} (hW : AEStronglyMeasurable W (τ.prod volume))
    (hBound : ∀ᵐ z ∂τ.prod volume,
      ‖W z‖ ≤ C * S.indicator (fun _ : Space => (1:ℝ)) z.2 *
        ‖spatialConvolution κ (fun y => F (z.1,y)) z.2‖) :
    Integrable W (τ.prod volume) := by
  let P := S.indicator (fun _ : Space => (1:ℝ))
  let L (t : ℝ) := ∫ y : Space, ‖F (t,y)‖
  have hP : Integrable P (volume : Measure Space) :=
    (integrable_indicator_iff hS.measurableSet).mpr
      (integrableOn_const hS.measure_lt_top.ne)
  have hI : Integrable (fun z : SpaceTime => (C*M*L z.1)*P z.2) (τ.prod volume) :=
    (hF.integral_norm_prod_left.const_mul (C*M)).mul_prod hP
  apply hI.mono' hW
  filter_upwards [hBound,(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae
    hF.prod_right_ae] with z hz ht
  calc
    ‖W z‖ ≤ C*P z.2*‖spatialConvolution κ (fun y => F (z.1,y)) z.2‖ := hz
    _ ≤ C*P z.2*(M*L z.1) := mul_le_mul_of_nonneg_left
      (spatialConvolution_norm_le_of_integrable κ ht hM z.2)
      (mul_nonneg hC (by by_cases hzS : z.2 ∈ S <;> simp [P,hzS]))
    _ = (C*M*L z.1)*P z.2 := by ring

end ChaplyginBlowup.Acoustic
