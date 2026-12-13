import ChaplyginBlowup.NewtonianPoisson

/-! Bounds on the Newtonian potential of a test function and its first derivatives at distance d from the support. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff Convolution

namespace ChaplyginBlowup.Newtonian
open Helmholtz VectorPotential

private theorem kernel_test_bound (K : Space → ℝ) (φ : ScalarTest) (x : Space) (C : ℝ)
    (hb : ∀ y ∈ tsupport (φ : Space → ℝ), |K (x-y)| ≤ C) :
    |∫ y, K y * φ (x-y)| ≤ C * ∫ y, |φ y| := by
  have hswap : (∫ y, K y * φ (x-y)) = ∫ y, K (x-y) * φ y := by
    simpa only [sub_sub_self] using
      (integral_sub_left_eq_self (fun y => K y * φ (x-y)) (volume : Measure Space) x).symm
  rw [hswap, ← integral_const_mul, ← Real.norm_eq_abs (∫ y, K (x-y) * φ y)]
  apply norm_integral_le_of_norm_le
  · exact ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.const_mul C)
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : y ∈ tsupport (φ : Space → ℝ)
    · exact mul_le_mul_of_nonneg_right (hb y hy) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, mul_zero, mul_zero]

theorem poisson_off_support (φ : ScalarTest) (x : Space) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ y ∈ tsupport (φ : Space → ℝ), d ≤ ‖x-y‖) :
    |poisson φ x| ≤ (normalization / d) * ∫ y, |φ y| := by
  apply kernel_test_bound potential
  intro y hy
  rw [potential, abs_mul, abs_neg, abs_of_nonneg normalization_pos.le, abs_inv,
    abs_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left normalization_pos.le hd (hsep y hy)

theorem poisson_partial_off_support (φ : ScalarTest) (i : Fin 3) (x : Space)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ tsupport (φ : Space → ℝ), d ≤ ‖x-y‖) :
    |partialDerivative (poisson φ) i x| ≤ (normalization / d^2) * ∫ y, |φ y| := by
  rw [poisson_partial]
  change |∫ y, potential y * fderiv ℝ (φ : Space → ℝ) (x-y) (axis i)| ≤ _
  rw [shifted_weak_derivative]
  apply kernel_test_bound (fun z => ⟪field z,axis i⟫)
  intro y hy
  have haxis : ‖axis i‖ = 1 := by simp [axis]
  calc
    _ ≤ ‖field (x-y)‖ * ‖axis i‖ := abs_real_inner_le_norm _ _
    _ = normalization / ‖x-y‖^2 := by rw [haxis, mul_one, field_norm]
    _ ≤ _ := div_le_div_of_nonneg_left normalization_pos.le (sq_pos_of_pos hd)
      (pow_le_pow_left₀ hd.le (hsep y hy) 2)

end ChaplyginBlowup.Newtonian
