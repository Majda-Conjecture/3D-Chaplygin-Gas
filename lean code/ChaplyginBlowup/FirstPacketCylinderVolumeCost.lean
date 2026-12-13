import ChaplyginBlowup.AngleProfile
import ChaplyginBlowup.Equation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual first packet's support volume and weight have a polynomial
cost in the original flow distortion, uniformly in its small cutoff radius. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed

theorem first_packet_cylinder_volume_cost {K ℓ R : ℝ}
    (hK : 1 ≤ K) (hℓ : 0 ≤ ℓ) (hℓ₁ : ℓ ≤ 1) (hR : 1 ≤ R) :
    Real.sqrt Angle.period*
      (((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2))))^(1/2:ℝ)).toReal*
      (1+K*(ℓ/2)/R)^(5/4:ℝ) ≤
        (4*Real.sqrt Angle.period*(1+Real.pi*4/3))*K^5 := by
  have hRadius : 0 ≤ K*(ℓ/2) ∧ K*(ℓ/2) ≤ K :=
    ⟨by positivity, mul_le_of_le_one_right (zero_le_one.trans hK) (by linarith only [hℓ₁])⟩
  have volumeEq : ((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2)))).toReal =
      (K*(ℓ/2))^3*(Real.pi*4/3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hRadius.1,ENNReal.toReal_ofReal (by positivity)]
  have rootBound : (((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2))))^(1/2:ℝ)).toReal ≤
      (1+Real.pi*4/3)*K^3 := by
    rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow]
    have hv : 0 ≤ ((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2)))).toReal :=
      ENNReal.toReal_nonneg
    calc
      _ ≤ 1+((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2)))).toReal :=
        Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hv]⟩
      _ ≤ 1+K^3*(Real.pi*4/3) := by
        rw [volumeEq]
        exact add_le_add (le_refl (1:ℝ))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRadius.1 hRadius.2 3) (by positivity))
      _ ≤ K^3+K^3*(Real.pi*4/3) := add_le_add (one_le_pow₀ hK) le_rfl
      _ = _ := by ring
  have weightBound : (1+K*(ℓ/2)/R)^(5/4:ℝ) ≤ 4*K^2 := by
    have hBase : 1 ≤ 1+K*(ℓ/2)/R :=
      le_add_of_nonneg_right (div_nonneg hRadius.1 (zero_le_one.trans hR))
    have hQuotient : K*(ℓ/2)/R ≤ K := (div_le_self hRadius.1 hR).trans hRadius.2
    calc
      _ ≤ (1+K*(ℓ/2)/R)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
      _ = (1+K*(ℓ/2)/R)^2 := Real.rpow_two _
      _ ≤ (2*K)^2 := pow_le_pow_left₀ (zero_le_one.trans hBase)
        (by linarith only [hK,hQuotient]) 2
      _ = _ := by ring
  calc
    _ ≤ (Real.sqrt Angle.period*((1+Real.pi*4/3)*K^3))*(4*K^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left rootBound (Real.sqrt_nonneg _)) weightBound
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Seed
