import ChaplyginBlowup.AcousticMomentum
import ChaplyginBlowup.NewtonianKernel
import Mathlib.Analysis.Calculus.Rademacher

/-! Classical derivatives of the truncated radial weight away from the sphere and its weak first derivative across the sphere. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz

/-- The value on the interface is immaterial for volume integration. -/
def weightGradient (R : ℝ) (x : Space) : Space :=
  if R < ‖x‖ then (-(‖x‖ ^ 3)⁻¹) • x else 0

theorem radialWeight_lipschitz {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal (R ^ 2)⁻¹) (radialWeight R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := max ‖x‖ R
  let b := max ‖y‖ R
  have ha : R ≤ a := le_max_right ..
  have hb : R ≤ b := le_max_right ..
  have hdist : dist a b ≤ dist x y := by
    simpa only [NNReal.coe_one,one_mul] using (lipschitzWith_one_norm.max_const R).dist_le_mul x y
  change dist a⁻¹ b⁻¹ ≤ _ * _
  rw [dist_inv_inv₀ (hR.trans_le ha).ne' (hR.trans_le hb).ne',
    Real.norm_of_nonneg (hR.trans_le ha).le,Real.norm_of_nonneg (hR.trans_le hb).le,
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg _))]
  calc
    _ ≤ dist x y / (a*b) := div_le_div_of_nonneg_right hdist (by positivity)
    _ ≤ dist x y / (R^2) := div_le_div_of_nonneg_left dist_nonneg (sq_pos_of_pos hR)
      (by rw [sq]; exact mul_le_mul ha hb hR.le (hR.trans_le ha).le)
    _ = _ := by ring

theorem hasGradientAt_radialWeight {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≠ R) :
    HasGradientAt (radialWeight R) (weightGradient R x) x := by
  rcases lt_or_gt_of_ne hx with hin | hout
  · rw [weightGradient,if_neg (not_lt.mpr hin.le)]
    apply (hasGradientAt_const x R⁻¹).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
    exact congrArg Inv.inv (max_eq_right (le_of_lt hy))
  · rw [weightGradient,if_pos hout]
    have hr := hR.trans hout
    have hsq := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.ne')).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hn : (fun y : Space => Real.sqrt (‖y‖^2)) = fun y : Space => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    change HasFDerivAt (fun y : Space => Real.sqrt (‖y‖^2)) _ _ at hsq
    rw [hn] at hsq
    have hi := (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hsq
    have hg : HasGradientAt (fun y : Space => ‖y‖⁻¹) ((-(‖x‖^3)⁻¹) • x) x := by
      apply hasGradientAt_iff_hasFDerivAt.mpr
      apply hi.congr_fderiv
      ext e
      simp [Real.sqrt_sq (norm_nonneg x),InnerProductSpace.toDual_apply_apply,innerSL_apply_apply]
      field_simp [hr.ne']
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with y hy
    exact congrArg Inv.inv (max_eq_left (le_of_lt hy))

theorem ae_off_sphere (R : ℝ) : ∀ᵐ x : Space ∂volume, ‖x‖ ≠ R := by
  rw [ae_iff]
  have hs : {x : Space | ¬ ‖x‖ ≠ R} = sphere (0 : Space) R := by
    ext x
    simp
  rw [hs]
  exact Measure.addHaar_sphere volume 0 R

theorem weightGradient_measurable (R : ℝ) : Measurable (weightGradient R) := by
  apply Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
  · exact ((continuous_norm.measurable.pow_const 3).inv.neg).smul measurable_id
  · exact measurable_const

theorem weightGradient_bound {R : ℝ} (hR : 0 < R) (x : Space) :
    ‖weightGradient R x‖ ≤ (R^2)⁻¹ := by
  by_cases h : R < ‖x‖
  · have hp := hR.trans h
    rw [weightGradient,if_pos h,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
    calc
      (‖x‖^3)⁻¹ * ‖x‖ = (‖x‖^2)⁻¹ := by field_simp [hp.ne']
      _ ≤ _ := (inv_le_inv₀ (sq_pos_of_pos hp) (sq_pos_of_pos hR)).mpr
        (pow_le_pow_left₀ hR.le h.le 2)
  · simpa [weightGradient,h] using sq_nonneg R

/-- No first-derivative surface term occurs for this continuous Lipschitz weight. -/
theorem radialWeight_weak_derivative_of_contDiffOne {R : ℝ} (hR : 0 < R)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (e : Space) :
    (∫ x, ⟪weightGradient R x,e⟫ * φ x) =
      -(∫ x, radialWeight R x * fderiv ℝ φ x e) := by
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by simp)
  have h := (radialWeight_lipschitz hR).integral_lineDeriv_mul_eq (μ := volume) hD hK e
  calc
    _ = ∫ x, lineDeriv ℝ (radialWeight R) x e * φ x := by
      apply integral_congr_ae
      filter_upwards [ae_off_sphere R] with x hx
      have hg := hasGradientAt_radialWeight hR hx
      rw [hg.differentiableAt.lineDeriv_eq_fderiv,← inner_gradient_left,hg.gradient]
    _ = _ := by
      rw [h,← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg]
      ring

theorem radialWeight_weak_derivative {R : ℝ} (hR : 0 < R) (φ : ScalarTest) (e : Space) :
    (∫ x, ⟪weightGradient R x,e⟫ * φ x) =
      -(∫ x, radialWeight R x * fderiv ℝ (φ : Space → ℝ) x e) :=
  radialWeight_weak_derivative_of_contDiffOne hR (φ.contDiff.of_le (by simp)) φ.hasCompactSupport e

end ChaplyginBlowup.Acoustic
