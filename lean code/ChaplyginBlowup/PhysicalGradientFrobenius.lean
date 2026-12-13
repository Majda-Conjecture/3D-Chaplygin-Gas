import ChaplyginBlowup.Equation
import Mathlib.Tactic

/-! The array norm for physical gradients in the locked manuscript. -/

noncomputable section

namespace ChaplyginBlowup

def spatialMatrixFrobeniusNorm (A : Space →L[ℝ] Space) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (A (axis i) j)^2)

theorem spatialMatrixFrobeniusNorm_le_two_opNorm (A : Space →L[ℝ] Space) :
    spatialMatrixFrobeniusNorm A ≤ 2*‖A‖ := by
  have hAxis (i : Fin 3) : ‖A (axis i)‖ ≤ ‖A‖ := by
    have h : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
    simpa only [h,mul_one] using A.le_opNorm (axis i)
  unfold spatialMatrixFrobeniusNorm
  apply (Real.sqrt_le_left (mul_nonneg zero_le_two (norm_nonneg _))).mpr
  calc
    _ = ∑ i : Fin 3, ‖A (axis i)‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ _i : Fin 3, ‖A‖^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hAxis i) 2
    _ ≤ (2*‖A‖)^2 := by
      rw [Fin.sum_univ_three]
      nlinarith only [sq_nonneg ‖A‖]

theorem jacobianSize_add_gradientNorm_le_of_opNorm {v : Space → Space} {c : Space → ℝ}
    {x : Space} {b : ℝ} (h : ‖fderiv ℝ v x‖+‖fderiv ℝ c x‖ ≤ b) :
    jacobianSize v x+‖fderiv ℝ c x‖ ≤ 2*b := by
  change spatialMatrixFrobeniusNorm (fderiv ℝ v x)+_ ≤ _
  have hv := spatialMatrixFrobeniusNorm_le_two_opNorm (fderiv ℝ v x)
  linarith only [h,hv,norm_nonneg (fderiv ℝ c x)]

end ChaplyginBlowup
