import ChaplyginBlowup.PhysicalGeometryInitialUnitScale
import ChaplyginBlowup.FirstRayGramCostAtScale

/-! At the first selected scale the geometric activation and the Gram
propagator can be bounded before choosing the packet frequency. -/

noncomputable section

open Set EulerPacketMovingFrame

namespace ChaplyginBlowup.Ray

theorem PhysicalGeometryData.first_activation_and_gram_le_exp
    {ι : Type*} (D : PhysicalGeometryData ι) {X z S K C : ℝ}
    (hz : 1 ≤ z) (hX : z^4 = X) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hLogK : Real.log K ≤ C*z)
    (hTheta : D.Θ ≤ 4*X^2) (hS : (X^(498:ℕ))⁻¹ ≤ S)
    (hStart : D.t₀ = 0) (hEnd : D.time D.H = S) (ht : D.t₀ ∈ D.S)
    (hUnit : ‖D.r D.center D.t₀‖ = 1) (hRadius : D.δ ≤ 1)
    (hChild : D.hchild = Real.exp z) :
    let A := 4480*(4:ℝ)^10
    let G := 2088+Real.log A+2*C+Real.log 16
    1 ≤ G ∧
    K^2*(560*D.Θ^10/D.ε) ≤ Real.exp (G*z) ∧
    8*Real.exp 6*D.δ*D.hchild/D.s₀ ≤ Real.exp (G*z) := by
  intro A G
  have hp := zero_lt_one.trans_le hz
  have hXpos : 0 < X := hX ▸ pow_pos hp 4
  have hA : 1 ≤ A := by norm_num [A]
  have hLogA := Real.log_nonneg hA
  have hLog16 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [hC,hLogA,hLog16]
  have hLogX : Real.log X ≤ 4*z := by
    rw [← hX,Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos hp]
  have hProd : A*K^2*X^520 ≤ Real.exp (G*z) := by
    calc
      _ = Real.exp (Real.log A+2*Real.log K+520*Real.log X) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hA),
          show 2*Real.log K = ((2:ℕ):ℝ)*Real.log K from rfl,
          show 520*Real.log X = ((520:ℕ):ℝ)*Real.log X from rfl,Real.exp_nat_mul,Real.exp_nat_mul,
          Real.exp_log (zero_lt_one.trans_le hK),Real.exp_log hXpos]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        dsimp only [G]
        nlinarith only [hLogK,hLogX,le_mul_of_one_le_right hLogA hz,
          mul_nonneg hLog16 hp.le,hz]
  have hScale := ChaplyginBlowup.Ray.PhysicalGeometryData.initial_scale_lower_of_unit D ht D.center hUnit
  have hPeak : 8*Real.exp 6*D.δ*D.hchild/D.s₀ ≤ 16*Real.exp 6*Real.exp z := by
    rw [hChild]
    apply (div_le_iff₀ D.ray_scale_pos).mpr
    calc
      _ ≤ (8*Real.exp 6)*Real.exp z :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hRadius) (Real.exp_nonneg _)
      _ = (16*Real.exp 6*Real.exp z)*((1:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  refine ⟨hG,(ChaplyginBlowup.Ray.PhysicalGeometryData.gram_factor_le_of_first_seed_scale D hXpos hTheta hS hStart hEnd).trans hProd,hPeak.trans ?_⟩
  calc
    _ = Real.exp (Real.log 16+6+z) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 16)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [G]
      nlinarith only [mul_nonneg hLogA hp.le,mul_nonneg hC hp.le,
        le_mul_of_one_le_right hLog16 hz,hz]

end ChaplyginBlowup.Ray
