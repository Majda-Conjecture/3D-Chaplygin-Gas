import ChaplyginBlowup.WeakGradient
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Localize the homogeneous Sobolev potential using the product rule, obtained by testing the L⁶ representative and its weak gradient. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Helmholtz

/-- There is no differentiability hypothesis on either the potential or its
weak gradient. The multiplier need not have bounded support. -/
theorem weak_gradient_product {u : Potential} {G : Fields (volume : Measure Space)}
    (hu : (u,G) ∈ homogeneousSpace volume) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : ScalarTest) (e : Space) :
    (∫ x, (χ x * u x) * fderiv ℝ φ x e) =
      -∫ x, ⟪χ x • G x + u x • gradient χ x,e⟫ * φ x := by
  let Φ : ScalarTest := ⟨fun x => χ x * φ x,hχ.mul φ.contDiff,φ.hasCompactSupport.mul_left,fun _ _ => trivial⟩
  let dφ (x : Space) := fderiv ℝ φ x e
  let dχ (x : Space) := fderiv ℝ χ x e
  have dφc : Continuous dφ := (φ.contDiff.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have dχc : Continuous dχ := (hχ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hu' := (Lp.memLp u).locallyIntegrable (by norm_num)
  let A (x : Space) := u x * (χ x * dφ x)
  let B (x : Space) := u x * (φ x * dχ x)
  let C (x : Space) := ⟪G x,e⟫ * (χ x * φ x)
  have iA : Integrable A volume :=
    hu'.integrable_smul_right_of_hasCompactSupport (hχ.continuous.mul dφc) ((φ.hasCompactSupport.fderiv_apply ℝ e).mul_left)
  have iB : Integrable B volume :=
    hu'.integrable_smul_right_of_hasCompactSupport (φ.continuous.mul dχc) φ.hasCompactSupport.mul_right
  have iC : Integrable C volume := ((Lp.memLp G).inner_const (𝕜 := ℝ) e).integrable_mul
    ((hχ.continuous.mul φ.continuous).memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport.mul_left)
  have hvol : (volume : Measure Space) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have h := weak_gradient hvol hu Φ e
  have he : (fun x => u x * fderiv ℝ Φ x e) = fun x => A x + B x := by
    funext x
    change u x * fderiv ℝ (fun y => χ y * φ y) x e = _
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)]
    simp only [A,B,dφ,dχ,add_apply,smul_apply,smul_eq_mul,mul_add]
  rw [he,integral_add iA iB] at h
  change (∫ x, A x) + (∫ x, B x) = -∫ x, C x at h
  have hleft : (fun x => (χ x * u x) * fderiv ℝ φ x e) = A := by funext x; dsimp [A,dφ]; ring
  have hright : (fun x => ⟪χ x • G x + u x • gradient χ x,e⟫ * φ x) = fun x => C x + B x := by
    funext x
    simp only [C,B,dχ,inner_add_left,real_inner_smul_left,inner_gradient_left]
    ring
  rw [hleft,hright,integral_add iC iB]
  linarith only [h]

end ChaplyginBlowup.Helmholtz
