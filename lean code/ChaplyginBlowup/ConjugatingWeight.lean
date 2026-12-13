import ChaplyginBlowup.Equation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The spatial weight ⟨x/R⟩ᵃ used for conjugation and its logarithmic gradient. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def conjugatingWeight (a R : ℝ) (x : Space) : ℝ :=
  (1 + ‖x‖^2/R^2)^(a/2)

theorem conjugatingWeight_pos (a R : ℝ) (x : Space) :
    0 < conjugatingWeight a R x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem conjugatingWeight_log_gradient (a : ℝ) {R : ℝ} (hR : 0 < R) (x : Space) :
    gradient (fun y => Real.log (conjugatingWeight a R y)) x =
      (a/(R^2+‖x‖^2)) • x := by
  let Q (y : Space) := 1 + ‖y‖^2/R^2
  have hQpos (y : Space) : 0 < Q y := by dsimp only [Q]; positivity
  have hQ : HasFDerivAt Q ((R^2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul ((R^2)⁻¹)).const_add 1
    simpa only [Q, div_eq_mul_inv, mul_comm] using h
  have hlog : HasFDerivAt (fun y => Real.log (conjugatingWeight a R y))
      ((a/2) • ((Q x)⁻¹ • ((R^2)⁻¹ • (2 • innerSL ℝ x)))) x := by
    have e : (fun y => Real.log (conjugatingWeight a R y)) =
        (fun y => (a/2)*Real.log (Q y)) := by
      funext y
      exact Real.log_rpow (hQpos y) (a/2)
    rw [e]
    exact (hQ.log (hQpos x).ne').const_mul (a/2)
  apply HasGradientAt.gradient
  change HasFDerivAt _ (InnerProductSpace.toDual ℝ Space ((a/(R^2+‖x‖^2)) • x)) x
  have hD : 0 < R^2 + ‖x‖^2 := by positivity
  have hq : Q x = (R^2+‖x‖^2)/R^2 := by
    dsimp only [Q]
    field_simp [hR.ne'] <;> ring
  have he : InnerProductSpace.toDual ℝ Space ((a/(R^2+‖x‖^2)) • x) =
      (a/2) • ((Q x)⁻¹ • ((R^2)⁻¹ • (2 • innerSL ℝ x))) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [InnerProductSpace.toDual_apply_apply, hq]
    simp only [real_inner_smul_left, smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hR.ne',hD.ne'] <;> ring
  rw [he]
  exact hlog

/-- The unweighted bound supplies the ordinary source rate. The weighted
bound is uniform in the spatial scale even arbitrarily far from the origin. -/
theorem conjugatingWeight_log_gradient_bounds (a : ℝ) {R : ℝ} (hR : 0 < R) (x : Space) :
    let g := gradient (fun y => Real.log (conjugatingWeight a R y)) x
    ‖g‖ ≤ |a|/(2*R) ∧ ‖x‖ * ‖g‖ ≤ |a| := by
  intro g
  have hD : 0 < R^2 + ‖x‖^2 := by positivity
  change ‖gradient (fun y => Real.log (conjugatingWeight a R y)) x‖ ≤ _ ∧
    ‖x‖ * ‖gradient (fun y => Real.log (conjugatingWeight a R y)) x‖ ≤ _
  rw [conjugatingWeight_log_gradient a hR, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hD,
    div_mul_eq_mul_div]
  constructor
  · apply (div_le_div_iff₀ hD (by positivity)).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (R - ‖x‖)]) (abs_nonneg a)
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [mul_nonneg (abs_nonneg a) (sq_nonneg R)]

end ChaplyginBlowup.Acoustic
