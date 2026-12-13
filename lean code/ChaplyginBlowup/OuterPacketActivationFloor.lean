import ChaplyginBlowup.OuterScaleWidths

/-! Local fast-scale estimates use only a lower bound for positive
activation, inherited from the first activation on the seed clock. -/
noncomputable section
namespace ChaplyginBlowup

theorem outerSlowWidth_zero_at_fastScale_le {z : ℝ} (hz : 1 ≤ z) (n : ℕ) :
    outerSlowWidth (outerFastScale z n) 0 ≤ outerSlowWidth z 0 := by
  have large : z ≤ outerFastScale z n := by
    induction n with
    | zero => rfl
    | succ k ih => exact ih.trans (le_self_pow₀ (hz.trans ih) (by decide : (2:ℕ) ≠ 0))
  change (((outerFastScale z n)^4)^498)⁻¹ ≤ ((z^4)^498)⁻¹
  have zpos : 0 < z := zero_lt_one.trans_le hz
  exact inv_anti₀ (pow_pos (pow_pos zpos _) _) (pow_le_pow_left₀ (pow_nonneg zpos.le _) (pow_le_pow_left₀ zpos.le large _) _)

theorem outer_positive_activation_floor {μ z t₁ t : ℝ} (hz : 1 ≤ z) (hμ : 0 ≤ μ)
    (seed : μ*t₁ = outerSlowWidth z 0) (advance : t₁ ≤ t) (n : ℕ) :
    outerSlowWidth (outerFastScale z n) 0 ≤ μ*t :=
  (outerSlowWidth_zero_at_fastScale_le hz n).trans (seed ▸ mul_le_mul_of_nonneg_left advance hμ)

end ChaplyginBlowup
