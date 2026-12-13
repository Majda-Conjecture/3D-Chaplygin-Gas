import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Choice of the real exponents and the parameter governing the lifespan in Theorem 1.1. -/
namespace ChaplyginBlowup

/-- The choice ℛ = s + 11 + s/η gives the strict inequality 1/(1 + η) < 1 − s/ℛ. -/
theorem seed_exponent_margin {s η : ℝ} (hs : 5/2 < s) (hη : 0 < η) :
    1 / (1 + η) < 1 - s / (s + 11 + s / η) := by
  have hs' : 0 < s := by linarith
  have hR : 0 < s + 11 + s / η := by positivity
  have h₁ : 0 < 1 + η := by positivity
  field_simp
  nlinarith [mul_pos hη hη]

/-- Choose d in terms of B, μ₀, and η alone to satisfy both the smallness and lifespan bounds. -/
theorem parameter_choice {B μ₀ η : ℝ} (hB : 0 < B) (hμ₀ : 0 < μ₀) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let μ := d * ε ^ (1 + η)
      0 < μ ∧ μ ≤ μ₀ ∧ B * μ ^ (1 / (1 + η)) ≤ ε / 2 ∧
        μ⁻¹ = d⁻¹ * ε ^ (-1 - η) := by
  let p := 1 + η
  have hp : 0 < p := by dsimp [p]; positivity
  have h2B : 0 < 2 * B := by positivity
  let d := min μ₀ (((2 * B)⁻¹) ^ p)
  have hd : 0 < d := lt_min hμ₀ (Real.rpow_pos_of_pos (inv_pos.mpr h2B) _)
  refine ⟨d, hd, ?_⟩
  intro ε hε hε₁
  have root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hsmall : d ^ (1 / p) ≤ (2 * B)⁻¹ := by
    calc
      d ^ (1 / p) ≤ (((2 * B)⁻¹)^p)^(1 / p) :=
        Real.rpow_le_rpow hd.le (min_le_right ..) (by positivity)
      _ = _ := root_pow (by positivity)
  have hεp := Real.rpow_pos_of_pos hε p
  change 0 < d * ε ^ p ∧ d * ε ^ p ≤ μ₀ ∧ B * (d * ε ^ p) ^ (1 / p) ≤ ε / 2 ∧ _
  refine ⟨mul_pos hd hεp, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_right hd.le (Real.rpow_le_one hε.le hε₁ hp.le)).trans (min_le_left ..)
  · rw [Real.mul_rpow hd.le hεp.le, root_pow hε.le]
    calc
      B * (d ^ (1 / p) * ε) ≤ B * ((2 * B)⁻¹ * ε) := by gcongr
      _ = ε / 2 := by field_simp
  · rw [show -1-η = -p by dsimp [p]; ring, Real.rpow_neg hε.le]
    simp [p, mul_comm]

end ChaplyginBlowup
