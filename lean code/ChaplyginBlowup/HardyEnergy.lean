import ChaplyginBlowup.TestSobolev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Energy proof of Hardy's inequality in three dimensions. Use ‖x‖² + δ with δ > 0 to regularize the multiplier at the origin. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Hardy
open Helmholtz

def denominator (δ : ℝ) (x : Space) : ℝ := ‖x‖^2 + δ

private theorem denom_pos {δ : ℝ} (hδ : 0 < δ) (x : Space) : 0 < denominator δ x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hδ

private theorem denom_smooth (δ : ℝ) : ContDiff ℝ ∞ (denominator δ) :=
  (contDiff_id.norm_sq ℝ).add contDiff_const

private def flux (f : ScalarTest) (δ : ℝ) (i : Fin 3) (x : Space) : ℝ :=
  f x^2 * x i * (denominator δ x)⁻¹

private theorem flux_smooth (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    ContDiff ℝ ∞ (flux f δ i) :=
  (((f.contDiff.pow 2).mul (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff).mul
    ((denom_smooth δ).inv (fun x => (denom_pos hδ x).ne')))

private theorem flux_compact (f : ScalarTest) (δ : ℝ) (i : Fin 3) : HasCompactSupport (flux f δ i) := by
  have h : HasCompactSupport (fun x => f x ^ 2) :=
    f.hasCompactSupport.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact h.mul_right.mul_right

private def fluxDerivative (f : ScalarTest) (δ : ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ (flux f δ i) x (axis i)

private theorem flux_integrable (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    Integrable (fluxDerivative f δ i) := by
  have h : Continuous (fluxDerivative f δ i) := ((flux_smooth f hδ i).continuous_fderiv_apply
    (by simp)).comp (continuous_id.prodMk continuous_const)
  exact h.integrable_of_hasCompactSupport ((flux_compact f δ i).fderiv_apply ℝ _)

private theorem flux_integral_zero (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    (∫ x, fluxDerivative f δ i x) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space)) (f := fun _ : Space => (1:ℝ)) (g := flux f δ i) (v := axis i)
    (by simp) (by
      simp only [one_mul]
      change Integrable (fluxDerivative f δ i) (volume : Measure Space)
      exact flux_integrable f hδ i)
    (by simpa only [one_mul] using (flux_smooth f hδ i).continuous.integrable_of_hasCompactSupport (flux_compact f δ i))
    (fun _ _ => differentiableAt_const _) (fun x _ => (flux_smooth f hδ i).differentiable (by simp) x)
  simpa [fluxDerivative] using h

private theorem inner_axis (v : Space) (i : Fin 3) : ⟪v,axis i⟫ = v i := by
  change ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = _
  simp [EuclideanSpace.inner_single_right]

private theorem flux_derivative (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (x : Space) :
    fluxDerivative f δ i x =
    (2 * f x * gradient f x i * x i + (f x)^2) / denominator δ x -
      2 * (f x)^2 * (x i)^2 / (denominator δ x)^2 := by
  have hd : HasFDerivAt (denominator δ) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const δ
  have hInv := (hasDerivAt_inv (denom_pos hδ x).ne').comp_hasFDerivAt x hd
  have hf := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.pow 2).mul
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have htotal := hf.mul hInv
  have haxis : (fderiv ℝ (f : Space → ℝ) x) (axis i) = gradient f x i := by
    rw [← inner_gradient_left, inner_axis]
  change (fderiv ℝ _ x) (axis i) = _
  rw [show fderiv ℝ (flux f δ i) x = _ from htotal.fderiv]
  have hcoord : (axis i) i = 1 := by simp [axis]
  simp [haxis, inner_axis, hcoord, div_eq_mul_inv, innerSL_apply_apply]
  ring

private theorem square_identity (d δ u : ℝ) (g x : Space) (hd : d = ‖x‖^2 + δ)
    (hpos : 0 < d) :
    4 * ‖g‖^2 + 2 * (∑ i : Fin 3,
        ((2*u*g i*x i + u^2)/d - 2*u^2*(x i)^2/d^2)) - u^2/d =
      ((∑ i : Fin 3, (2*d*g i + u*x i)^2) + 5*δ*u^2) / d^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hd
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  field_simp [hpos.ne']
  linear_combination (5*u^2) * hd

theorem regularized_energy (f : ScalarTest) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (f x)^2 / denominator δ x ≤ 4 * ∫ x, ‖gradient f x‖^2 := by
  let V := fun x => ∑ i : Fin 3, fluxDerivative f δ i x
  have hV : Integrable V := integrable_finsetSum _ (fun i _ => flux_integrable f hδ i)
  have hVz : (∫ x, V x) = 0 := by
    rw [show (∫ x, V x) = ∑ i : Fin 3, ∫ x, fluxDerivative f δ i x from
      integral_finsetSum _ (fun i _ => flux_integrable f hδ i)]
    simp [flux_integral_zero f hδ]
  have hfi : Integrable (fun x => (f x)^2 / denominator δ x) := by
    have hc := (f.continuous.pow 2).div (denom_smooth δ).continuous (fun x => (denom_pos hδ x).ne')
    apply hc.integrable_of_hasCompactSupport
    simp only [div_eq_mul_inv]
    have hsq : HasCompactSupport (fun x => (f x)^2) :=
      f.hasCompactSupport.comp_left (g := fun t : ℝ => t^2) (by norm_num)
    exact hsq.mul_right (f' := fun x : Space => (denominator δ x)⁻¹)
  have hgi : Integrable (fun x => ‖gradient f x‖^2) :=
    (gradient_memLp (μ := volume) f.contDiff f.hasCompactSupport).integrable_norm_pow (p := 2) (by decide)
  have hpt (x : Space) : (f x)^2 / denominator δ x ≤
      4 * ‖gradient f x‖^2 + 2 * V x := by
    have he := square_identity (denominator δ x) δ (f x) (gradient f x) x rfl (denom_pos hδ x)
    have hnn : 0 ≤ ((∑ i : Fin 3, (2 * denominator δ x * gradient f x i + f x * x i)^2) +
        5*δ*(f x)^2) / (denominator δ x)^2 := by positivity
    change _ ≤ _ + 2 * (∑ i : Fin 3, fluxDerivative f δ i x)
    simp only [flux_derivative f hδ]
    linarith only [he,hnn]
  have hle := integral_mono hfi ((hgi.const_mul 4).add (hV.const_mul 2)) hpt
  change (∫ x, (f x)^2 / denominator δ x) ≤ ∫ x, (4 * ‖gradient f x‖^2 + 2 * V x) at hle
  rw [integral_add (hgi.const_mul 4) (hV.const_mul 2), integral_const_mul, integral_const_mul, hVz] at hle
  simpa only [mul_zero, add_zero] using hle

end ChaplyginBlowup.Hardy
