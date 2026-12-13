import ChaplyginBlowup.NewtonianFlux
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The Newtonian potential of a smooth compactly supported vector field and the inversion formula for gradients of test functions. -/
noncomputable section
open MeasureTheory Metric
open scoped ContDiff Convolution RealInnerProductSpace

namespace ChaplyginBlowup.Newtonian
open Helmholtz

def potentialOf (H : Space → Space) : Space → ℝ := field ⋆[innerSL ℝ, volume] H

theorem potentialOf_integrable {H : Space → Space} (hH : Continuous H)
    (hK : HasCompactSupport H) (x : Space) :
    Integrable (fun y => ⟪field y, H (x-y)⟫) :=
  hK.convolutionExists_right (innerSL ℝ) field_locally_integrable hH x

theorem potentialOf_smooth {H : Space → Space} (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) : ContDiff ℝ ∞ (potentialOf H) :=
  hK.contDiff_convolution_right (innerSL ℝ) field_locally_integrable hH

def reflected (φ : ScalarTest) (x : Space) : ScalarTest :=
  ⟨fun z => φ (x-z), φ.contDiff.comp (contDiff_const.sub contDiff_id),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x), fun _ _ => trivial⟩

theorem reflected_apply (φ : ScalarTest) (x z : Space) : reflected φ x z = φ (x-z) := rfl

theorem reflected_gradient (φ : ScalarTest) (x z : Space) :
    gradient (reflected φ x) z = -gradient φ (x-z) := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left, inner_neg_left, inner_gradient_left]
  have h := (φ.contDiff.differentiable (by simp) (x-z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
  change HasFDerivAt (fun w : Space => φ (x-w)) _ z at h
  change fderiv ℝ (fun w : Space => φ (x-w)) z e = _
  rw [h.fderiv]
  simp

/-- Applying the potential operator to the gradient of a smooth compactly supported scalar function recovers the function pointwise. -/
theorem reconstruct_test (φ : ScalarTest) : potentialOf (gradient φ) = φ := by
  funext x
  change (∫ z, ⟪field z, gradient φ (x-z)⟫) = φ x
  simpa only [reflected_gradient, inner_neg_right, integral_neg, reflected_apply, sub_zero, neg_inj] using
    fundamental_flux (reflected φ x)

end ChaplyginBlowup.Newtonian
