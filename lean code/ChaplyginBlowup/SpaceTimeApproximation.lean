import ChaplyginBlowup.SpaceTimeConvolution
import ChaplyginBlowup.RadialEnvelope
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smooth spacetime kernels of unit mass and the L² estimate for their averages. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped Topology Convolution ENNReal ContDiff
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

def smoothingRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem smoothingRadius_pos (n : ℕ) : 0 < smoothingRadius n := by dsimp [smoothingRadius]; positivity
theorem smoothingRadius_zero : Tendsto smoothingRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def smoothingBump (n : ℕ) : ContDiffBump (0 : SpaceTime) :=
  ⟨smoothingRadius n/2,smoothingRadius n,half_pos (smoothingRadius_pos n),half_lt_self (smoothingRadius_pos n)⟩

def smoothingKernel (n : ℕ) := (smoothingBump n).normed (volume : Measure SpaceTime)

theorem smoothingKernel_properties (n : ℕ) : ContDiff ℝ ∞ (smoothingKernel n) ∧
    HasCompactSupport (smoothingKernel n) ∧ (∀ y, 0 ≤ smoothingKernel n y) ∧
    (∫ y, smoothingKernel n y) = 1 ∧ tsupport (smoothingKernel n) = closedBall 0 (smoothingRadius n) :=
  ⟨(smoothingBump n).contDiff_normed,(smoothingBump n).hasCompactSupport_normed,
    (smoothingBump n).nonneg_normed,(smoothingBump n).integral_normed,(smoothingBump n).tsupport_normed_eq⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem mollify_eq_kernel_first (κ : SpaceTime → ℝ) (u : SpaceTime → E) :
    mollify κ u = κ ⋆[lsmul ℝ ℝ,volume] u := convolution_flip (lsmul ℝ ℝ)

theorem mollify_ae_limit {u : SpaceTime → E} (hu : LocallyIntegrable u volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => mollify (smoothingKernel n) u z) atTop (𝓝 (u z)) := by
  simp only [mollify_eq_kernel_first]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := smoothingBump)
    smoothingRadius_zero (K := 2) (Eventually.of_forall fun n => by dsimp [smoothingBump]; linarith) hu

def bumpMeasure (φ : ContDiffBump (0 : SpaceTime)) : Measure SpaceTime :=
  volume.withDensity fun y => ENNReal.ofReal (φ.normed volume y)

instance bumpMeasure_probability (φ : ContDiffBump (0 : SpaceTime)) : IsProbabilityMeasure (bumpMeasure φ) := by
  constructor
  rw [bumpMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume)) (Eventually.of_forall (φ.nonneg_normed (μ := volume))),
    φ.integral_normed]
  simp

theorem ae_bump_ball (φ : ContDiffBump (0 : SpaceTime)) : ∀ᵐ y ∂bumpMeasure φ, ‖y‖ < φ.rOut := by
  apply (ae_withDensity_iff (φ.continuous_normed (μ := volume)).measurable.ennreal_ofReal).mpr
  apply Eventually.of_forall
  intro y hy
  have hs : y ∈ Function.support (φ.normed volume) := fun h => hy (by rw [h]; simp)
  rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hs
  exact hs

omit [CompleteSpace E] in
theorem mollify_as_average (φ : ContDiffBump (0 : SpaceTime)) (u : SpaceTime → E) (z : SpaceTime) :
    mollify (φ.normed volume) u z = ∫ y, u (z-y) ∂bumpMeasure φ := by
  rw [mollify_eq_kernel_first,bumpMeasure,integral_withDensity_eq_integral_toReal_smul
    (φ.continuous_normed (μ := volume)).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _),convolution_def,lsmul_apply]

omit [CompleteSpace E] in
theorem bump_integrable_translate (φ : ContDiffBump (0 : SpaceTime)) {u : SpaceTime → E}
    (hu : LocallyIntegrable u volume) (z : SpaceTime) : Integrable (fun y => u (z-y)) (bumpMeasure φ) := by
  apply (integrable_withDensity_iff_integrable_smul₀' (φ.continuous_normed (μ := volume)).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _)]
  exact φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hu z

omit [CompleteSpace E] in
/-- Squared L² norm of a probability average. Both integrations are on the actual fields. -/
theorem average_l2_sq_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [IsProbabilityMeasure ν] (F : X × Y → E)
    (hm : AEStronglyMeasurable F (μ.prod ν)) :
    (eLpNorm (fun x => ∫ y, F (x,y) ∂ν) 2 μ)^2 ≤ ∫⁻ y, (eLpNorm (fun x => F (x,y)) 2 μ)^2 ∂ν := by
  rw [l2_square_integral]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F (x,y)‖ₑ^2 ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm.prodMk_left] with x hx
      rw [← l2_square_integral]
      apply pow_le_pow_left' _ 2
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hx
    _ = ∫⁻ y, ∫⁻ x, ‖F (x,y)‖ₑ^2 ∂μ ∂ν := lintegral_lintegral_swap (hm.enorm.pow_const (2:ℕ))
    _ = _ := by simp only [l2_square_integral]

theorem mollify_l2_error_le (φ : ContDiffBump (0 : SpaceTime)) {u : SpaceTime → E}
    (hm : StronglyMeasurable u) (hu : LocallyIntegrable u volume) (C : ℝ≥0∞)
    (h : ∀ y : SpaceTime, ‖y‖ < φ.rOut → eLpNorm (fun x => u (x-y)-u x) 2 volume ≤ C) :
    eLpNorm (fun x => mollify (φ.normed volume) u x-u x) 2 volume ≤ C := by
  let F (p : SpaceTime × SpaceTime) := u (p.1-p.2) - u p.1
  have hmF : StronglyMeasurable F := (hm.comp_measurable (measurable_fst.sub measurable_snd)).sub (hm.comp_measurable measurable_fst)
  have he (x : SpaceTime) : mollify (φ.normed volume) u x-u x = ∫ y, F (x,y) ∂bumpMeasure φ := by
    rw [mollify_as_average]
    change _ = ∫ y, u (x-y)-u x ∂bumpMeasure φ
    rw [integral_sub (bump_integrable_translate φ hu x) (integrable_const _)]
    simp
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two]
  simp_rw [he]
  refine (average_l2_sq_le F hmF.aestronglyMeasurable).trans ?_
  calc
    _ ≤ ∫⁻ _ : SpaceTime, C^2 ∂bumpMeasure φ := lintegral_mono_ae ((ae_bump_ball φ).mono
      (fun y hy => pow_le_pow_left' (h y hy) 2))
    _ = C^2 := by simp

end ChaplyginBlowup.Acoustic
