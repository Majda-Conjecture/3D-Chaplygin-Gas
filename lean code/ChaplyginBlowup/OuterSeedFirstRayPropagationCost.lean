import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow

/-! The actual first-ray comparison constant uses the retained
geometric scales on the original physical window. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

/-- The first Gram propagation factor is controlled at the exact
seed's Mach scale. The packet cutoff scale is accounted for separately. -/
theorem FirstOuterRayPhysicalFlow.gram_propagation_log_le
    {μ S ℓ K X G Cflow : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hX : 1 ≤ X) (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hΘ : ray.data.Θ ≤ 4*X^2) (hε : ray.data.ε = (X^500)⁻¹)
    (hTime : Real.log (1+S/μ) ≤ 7*G) (hFlow : Real.log K ≤ Cflow*G)
    (hXG : Real.log X ≤ G) :
    let J := (K^2*(560*ray.data.Θ^10/ray.data.ε))*(1+S/μ)
    1 ≤ J ∧ Real.log J ≤ (Real.log 560+10*Real.log 4+527+2*Cflow)*G := by
  intro J
  let θ := ray.data.Θ
  let T := S/μ
  have hθ : 1 ≤ θ := ray.data.Theta_lower
  have hT : 0 < T := ray.time_pos
  have hT₁ : 1 ≤ 1+T := le_add_of_nonneg_right hT.le
  have hJ : J = K^2*(560*θ^10*X^500)*(1+T) := by
    dsimp only [J,θ,T]
    rw [hε,div_inv_eq_mul]
  have hLower : 1 ≤ J := by
    rw [hJ]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK)
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hθ)) (one_le_pow₀ hX))) hT₁
  refine ⟨hLower,?_⟩
  have hθBudget : Real.log θ ≤ Real.log 4+2*Real.log X := calc
    _ ≤ Real.log (4*X^2) := Real.log_le_log (zero_lt_one.trans_le hθ) hΘ
    _ = _ := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      norm_num
  have hLog : Real.log J = 2*Real.log K+Real.log 560+10*Real.log θ+
      500*Real.log X+Real.log (1+T) := by
    rw [hJ,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
    ring
  have hConst : 0 ≤ Real.log 560+10*Real.log 4 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 560)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    positivity
  rw [hLog]
  have hPaid := le_mul_of_one_le_right hConst hG
  nlinarith only [hθBudget,hTime,hFlow,hXG,hPaid]

end ChaplyginBlowup.Seed
