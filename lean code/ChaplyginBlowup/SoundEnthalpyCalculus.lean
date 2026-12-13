import ChaplyginBlowup.SoundSpeed
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The actual Chaplygin enthalpy Hessian and its change under a sound
speed perturbation. These identities apply to the approximate fields
before imposing either Euler equation. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem enthalpy_gradient_of_soundSpeed {c : Space → ℝ} {x : Space} (hc : DifferentiableAt ℝ c x) :
    gradient (fun y => (1-c y^2)/2) x = -(c x) • gradient c x := by
  have he : (fun y => (1-c y^2)/2) = fun y => (1/2:ℝ)*(1-c y*c y) := by
    funext y
    ring
  have hD : DifferentiableAt ℝ (fun y => 1-c y*c y) x :=
    (differentiableAt_const (c := (1:ℝ))).sub (hc.mul hc)
  unfold gradient
  rw [he,fderiv_const_mul hD,fderiv_const_sub,fderiv_fun_mul hc hc,← add_smul,
    ← neg_smul,smul_smul,map_smul]
  rw [show (1/2:ℝ)*(-(c x+c x)) = -(c x) by ring]

theorem enthalpy_hessian_of_soundSpeed {c : Space → ℝ} {x : Space}
    (hc : Differentiable ℝ c) (hg : DifferentiableAt ℝ (gradient c) x) :
    fderiv ℝ (gradient (fun y => (1-c y^2)/2)) x =
      -(c x) • fderiv ℝ (gradient c) x - rankOne ℝ (gradient c x) (gradient c x) := by
  have he : gradient (fun y => (1-c y^2)/2) = fun y => -c y • gradient c y :=
    funext fun y => enthalpy_gradient_of_soundSpeed (hc y)
  have hGrad : HasGradientAt c (gradient c x) x := (hc x).hasFDerivAt.hasGradientAt
  have hc' : fderiv ℝ c x = innerSL ℝ (gradient c x) :=
    hGrad.hasFDerivAt.fderiv
  have hNeg : HasFDerivAt (fun y => -c y) (-fderiv ℝ c x) x := (hc x).hasFDerivAt.neg
  have hProd := (hNeg.smul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => -c y • gradient c y) x = _ at hProd
  rw [he,hProd,hc']
  apply ContinuousLinearMap.ext
  intro d
  simp only [add_apply,smul_apply,smulRight_apply,neg_apply,rankOne_apply,sub_apply,
    neg_smul,innerSL_apply_apply,sub_eq_add_neg] <;> module

theorem gradient_add_of_differentiable {c u : Space → ℝ}
    (hc : Differentiable ℝ c) (hu : Differentiable ℝ u) :
    gradient (c+u) = gradient c+gradient u := by
  funext x
  simp only [gradient,Pi.add_apply,fderiv_add (hc x) (hu x),map_add]

set_option maxHeartbeats 3000000 in
theorem enthalpy_hessian_perturbation {c u : Space → ℝ} {x : Space}
    (hc : Differentiable ℝ c) (hu : Differentiable ℝ u)
    (hc' : DifferentiableAt ℝ (gradient c) x) (hu' : DifferentiableAt ℝ (gradient u) x) :
    fderiv ℝ (gradient (fun y => (1-(c y+u y)^2)/2)) x -
        fderiv ℝ (gradient (fun y => (1-c y^2)/2)) x =
      -c x • fderiv ℝ (gradient u) x - u x • fderiv ℝ (gradient c+gradient u) x -
        rankOne ℝ (gradient u x) (gradient c x) - rankOne ℝ (gradient c x+gradient u x) (gradient u x) := by
  have hg : DifferentiableAt ℝ (gradient (c+u)) x := by
    rw [gradient_add_of_differentiable hc hu]
    exact hc'.add hu'
  change fderiv ℝ (gradient (fun y => (1-(c+u) y^2)/2)) x -
      fderiv ℝ (gradient (fun y => (1-c y^2)/2)) x = _
  rw [enthalpy_hessian_of_soundSpeed (hc.add hu) hg,enthalpy_hessian_of_soundSpeed hc hc',
    gradient_add_of_differentiable hc hu,fderiv_add hc' hu']
  apply ContinuousLinearMap.ext
  intro d
  simp only [sub_apply,smul_apply,rankOne_apply,Pi.add_apply,add_apply,inner_add_left,
    add_smul,smul_add]
  module

end ChaplyginBlowup.Acoustic
