import ChaplyginBlowup.Equation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic

/-! The Hessian of the three-dimensional Newtonian potential for the Laplacian away from the origin. -/
noncomputable section
open Filter
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Newtonian

def normalization : ℝ := (4 * Real.pi)⁻¹
theorem normalization_pos : 0 < normalization := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

def potential (x : Space) : ℝ := -normalization * ‖x‖⁻¹
def field (x : Space) : Space := (normalization / ‖x‖^3) • x

theorem field_norm (x : Space) : ‖field x‖ = normalization / ‖x‖^2 := by
  rw [field, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg normalization_pos.le (by positivity))]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [norm_ne_zero_iff.mpr hx]

private theorem hasFDerivAt_radius {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr := (norm_pos_iff.mpr hx).ne'
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hs : (fun y : Space => Real.sqrt (‖y‖^2)) = fun y : Space => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg _)
  change HasFDerivAt (fun y : Space => Real.sqrt (‖y‖^2)) _ _ at hd
  rw [hs] at hd
  apply hd.congr_fderiv
  ext v
  simp [Real.sqrt_sq (norm_nonneg x), innerSL_apply_apply]
  ring

theorem gradient_eq_field {x : Space} (hx : x ≠ 0) : gradient potential x = field x := by
  have hr := (norm_pos_iff.mpr hx).ne'
  have hd := ((hasDerivAt_inv hr).const_mul (-normalization)).comp_hasFDerivAt x (hasFDerivAt_radius hx)
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply hd.congr_fderiv
  ext v
  simp [InnerProductSpace.toDual_apply_apply, field, innerSL_apply_apply]
  field_simp [hr]

private def kernel (x : Space) : Space →L[ℝ] Space :=
  (normalization / ‖x‖^3) • ContinuousLinearMap.id ℝ Space -
    (3*normalization / ‖x‖^5) • (innerSL ℝ x).smulRight x

private theorem hasFDerivAt_field {x : Space} (hx : x ≠ 0) : HasFDerivAt field (kernel x) x := by
  have hr := (norm_pos_iff.mpr hx).ne'
  have hd := ((hasDerivAt_zpow (-3) ‖x‖ (.inl hr)).const_mul normalization).comp_hasFDerivAt x (hasFDerivAt_radius hx)
  have he : (fun y : Space => normalization * (‖y‖ ^ (-3:ℤ))) = fun y : Space => normalization / ‖y‖^3 := by
    ext y
    simp [div_eq_mul_inv]
  change HasFDerivAt (fun y : Space => normalization * (‖y‖ ^ (-3:ℤ))) _ _ at hd
  rw [he] at hd
  apply (hd.smul (hasFDerivAt_id x)).congr_fderiv
  ext v i
  simp [kernel, innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply]
  field_simp [hr]
  ring

/-- Differentiate the gradient in the Fréchet sense to obtain the explicit action of the Hessian on a vector v. -/
theorem hessian_apply {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (gradient potential) x v =
    (normalization / ‖x‖^3) • v - (3*normalization / ‖x‖^5) • (⟪x,v⟫ • x) := by
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx
  have he : gradient potential =ᶠ[𝓝 x] field := hnear.mono fun _ hy => gradient_eq_field hy
  rw [he.fderiv_eq, (hasFDerivAt_field hx).fderiv]
  rfl

/-- The operator norm of the Hessian is bounded by 1/(π ‖x‖³) away from the origin. -/
theorem hessian_bound {x : Space} (hx : x ≠ 0) :
    ‖fderiv ℝ (gradient potential) x‖ ≤ 1 / (Real.pi * ‖x‖^3) := by
  have hr := norm_pos_iff.mpr hx
  have h₃ : 0 ≤ normalization / ‖x‖^3 := div_nonneg normalization_pos.le (pow_nonneg hr.le _)
  have h₅ : 0 ≤ 3*normalization / ‖x‖^5 :=
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) normalization_pos.le) (pow_nonneg hr.le _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [hessian_apply hx]
  calc
    _ ≤ ‖(normalization / ‖x‖^3) • v‖ + ‖(3*normalization / ‖x‖^5) • (⟪x,v⟫ • x)‖ := norm_sub_le _ _
    _ = (normalization / ‖x‖^3) * ‖v‖ + (3*normalization / ‖x‖^5) * (‖⟪x,v⟫‖ * ‖x‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₃, abs_of_nonneg h₅]
    _ ≤ (normalization / ‖x‖^3) * ‖v‖ + (3*normalization / ‖x‖^5) * ((‖x‖ * ‖v‖) * ‖x‖) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) x v) (norm_nonneg x)) h₅)
    _ = _ := by
      unfold normalization
      field_simp [hr.ne', Real.pi_ne_zero]
      ring

end ChaplyginBlowup.Newtonian
