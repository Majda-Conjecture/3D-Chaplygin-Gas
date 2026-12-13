import ChaplyginBlowup.RadialWeight
import ChaplyginBlowup.MorawetzCurrent

/-! The radial divergence identity gives the full energy inside the ball and the tangential gradient energy outside it. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

theorem radialMultiplier_derivative {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≠ R) (z : Space) :
    fderiv ℝ (radialMultiplier R) x z =
      radialWeight R x • z + ⟪weightGradient R x,z⟫ • x := by
  have hg := hasGradientAt_radialWeight hR hx
  change fderiv ℝ (fun y : Space => radialWeight R y • y) x z = _
  rw [fderiv_fun_smul hg.differentiableAt differentiableAt_fun_id,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,fderiv_fun_id,ContinuousLinearMap.id_apply,
    ← inner_gradient_left,hg.gradient]

theorem radialWeight_scaled_bound {R : ℝ} (hR : 0 < R) (x : Space) :
    ‖x‖^2 * ‖weightGradient R x‖ ≤ 1 := by
  by_cases ho : R < ‖x‖
  · have hp := hR.trans ho
    rw [weightGradient,if_pos ho,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp [hp.ne'])
  · simp [weightGradient,ho]

theorem radialMultiplier_scaled_derivative {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≠ R) (z : Space) :
    ‖x‖ * ‖fderiv ℝ (radialMultiplier R) x z‖ ≤ 2 * ‖z‖ := by
  have hw : 0 ≤ radialWeight R x := inv_nonneg.mpr (hR.trans_le (le_max_right ..)).le
  have hθ : radialWeight R x * ‖x‖ ≤ 1 := by
    simpa only [radialMultiplier,norm_smul,Real.norm_of_nonneg hw] using radialMultiplier_norm hR x
  have hbound := radialWeight_scaled_bound hR x
  calc
    _ ≤ ‖x‖ * (radialWeight R x*‖z‖ + (‖weightGradient R x‖*‖z‖)*‖x‖) := by
      rw [radialMultiplier_derivative hR hx]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_of_nonneg hw]
      gcongr
      exact norm_inner_le_norm (𝕜 := ℝ) _ _
    _ = (radialWeight R x*‖x‖ + ‖x‖^2*‖weightGradient R x‖)*‖z‖ := by ring
    _ ≤ _ := by exact mul_le_mul_of_nonneg_right (by linarith only [hθ,hbound]) (norm_nonneg _)

def tangentialPart (x q : Space) : Space := q - (⟪x,q⟫ / ‖x‖^2) • x

theorem tangentialPart_sq {x : Space} (hx : x ≠ 0) (q : Space) :
    ‖tangentialPart x q‖^2 = ‖q‖^2 - ⟪x,q⟫^2/‖x‖^2 := by
  rw [tangentialPart,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_comm q x]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

def radialBulk (R a b p : ℝ) (x q : Space) : ℝ :=
  (radialWeight R x + ⟪weightGradient R x,x⟫)/2*b*p^2 +
  (radialWeight R x - ⟪weightGradient R x,x⟫)/2*a*‖q‖^2 +
  a*⟪weightGradient R x,q⟫*⟪x,q⟫

/-- The two positive volume terms of the radial multiplier identity. -/
theorem radialBulk_eq {R : ℝ} (hR : 0 < R) (a b p : ℝ) (x q : Space) :
    radialBulk R a b p x q =
      if R < ‖x‖ then a/‖x‖*‖tangentialPart x q‖^2
      else (b*p^2+a*‖q‖^2)/(2*R) := by
  by_cases ho : R < ‖x‖
  · have hr := hR.trans ho
    simp only [radialBulk,radialWeight,weightGradient,if_pos ho,max_eq_left ho.le,
      real_inner_smul_left,real_inner_self_eq_norm_sq,tangentialPart_sq (norm_pos_iff.mp hr)]
    field_simp [hr.ne']
    ring
  · simp only [radialBulk,radialWeight,weightGradient,if_neg ho,max_eq_right (le_of_not_gt ho),
      inner_zero_left,add_zero,sub_zero,mul_zero,zero_mul]
    ring

def morawetzRemainder (R : ℝ) (c p ψ : Space → ℝ) (v : Space → Space) (x : Space) : ℝ :=
  let X := radialMultiplier R x
  let g := weightGradient R x
  let q := gradient ψ x
  (1/2:ℝ)*(fderiv ℝ (fun y => (c y)^3) x X * (p x)^2 +
    fderiv ℝ (fun y => (c y)⁻¹) x X * ‖q‖^2 + ⟪g,gradient (fun y => (c y)⁻¹) x⟫*(ψ x)^2) +
    p x * (⟪fderiv ℝ (radialMultiplier R) x (v x) - fderiv ℝ v x X,q⟫ + ⟪g,v x⟫*ψ x)

/-- The product differentiated against the singular radial Laplacian is exactly c⁻¹ψ². -/
theorem weighted_current_terms {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≠ R)
    {c p ψ : Space → ℝ} (v : Space → Space) (hc : DifferentiableAt ℝ c x) (hc₀ : c x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) :
    let q := gradient ψ x
    let θ := radialWeight R x
    let g := weightGradient R x
    θ*(-(1/2:ℝ)*((c x)⁻¹*‖q‖^2+(c x)^3*(p x)^2)
      + (1/2:ℝ)*(fderiv ℝ (fun y => (c y)^3) x x*(p x)^2 +
        fderiv ℝ (fun y => (c y)⁻¹) x x*‖q‖^2)
      + p x*⟪v x-fderiv ℝ v x x,q⟫) - ⟪g,momentumCurrent c p ψ v x⟫ =
      -radialBulk R (c x)⁻¹ ((c x)^3) (p x) x q + morawetzRemainder R c p ψ v x -
      (1/2:ℝ)*⟪g,gradient (fun y => (c y)⁻¹*(ψ y)^2) x⟫ := by
  have product_deriv (z : Space) :
      ⟪z,gradient (fun y => (c y)⁻¹*(ψ y)^2) x⟫ =
        ⟪z,gradient (fun y => (c y)⁻¹) x⟫ * (ψ x)^2 +
        2*(c x)⁻¹ * ψ x * ⟪z,gradient ψ x⟫ := by
    have pair (u : Space → ℝ) : ⟪z,gradient u x⟫ = fderiv ℝ u x z := by
      rw [real_inner_comm,inner_gradient_left]
    rw [pair,pair,pair]
    have ha : DifferentiableAt ℝ (fun y => (c y)⁻¹) x := hc.inv hc₀
    have hsq : DifferentiableAt ℝ (fun y => (ψ y)^2) x := hψ.pow 2
    rw [fderiv_fun_mul ha hsq,fderiv_fun_pow 2 hψ]
    simp
    ring
  dsimp only
  rw [product_deriv]
  simp only [momentumCurrent,dilation,vectorFlux,radialBulk,morawetzRemainder,
    radialMultiplier_derivative hR hx,radialMultiplier,inner_add_right,inner_add_left,inner_sub_right,
    inner_sub_left,real_inner_smul_right,real_inner_smul_left,map_smul,smul_eq_mul]
  ring

end ChaplyginBlowup.Acoustic
