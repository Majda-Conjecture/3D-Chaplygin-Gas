import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale
import ChaplyginBlowup.PreparedPacketRadialFrequencyBudget

/-! The first leading wave pays the original L1 plus T^(3/4) L4
radial factor. The physical Mach factor is retained in the time term. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The physical clock cancels three quarters of the Mach loss in the
fourth radial moment. This estimate is uniform for all 0 < mu <= 1. -/
theorem first_packet_leading_radial_factor_bound
    {z μ T L A : ℝ} (hz : 0 ≤ z) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hT : 0 ≤ T) (hClock : μ*T ≤ 1) (hL : 0 ≤ L)
    (hSupport : L ≤ Real.exp (-7*z)) (hA : A ≤ μ*Real.exp ((3/2:ℝ)*z)) :
    A*(L+T^(3/4:ℝ)*L^(1/4:ℝ)) ≤ 2*Real.exp (-(1/4:ℝ)*z) := by
  have clock : μ*T^(3/4:ℝ) ≤ 1 := by
    calc
      _ = μ^(1/4:ℝ)*(μ*T)^(3/4:ℝ) := by
        rw [Real.mul_rpow hμ.le hT,← mul_assoc,← Real.rpow_add hμ]
        norm_num
      _ ≤ 1*1 := mul_le_mul (Real.rpow_le_one hμ.le hμ₁ (by norm_num))
        (Real.rpow_le_one (mul_nonneg hμ.le hT) hClock (by norm_num)) (by positivity) zero_le_one
      _ = 1 := one_mul _
  have moment (p : ℝ) (hp : (1:ℝ)/4 ≤ p) :
      Real.exp ((3/2:ℝ)*z)*L^p ≤ Real.exp (-(1/4:ℝ)*z) := by
    calc
      _ ≤ Real.exp ((3/2:ℝ)*z)*(Real.exp (-7*z))^p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hL hSupport ((by norm_num : (0:ℝ) ≤ 1/4).trans hp)) (Real.exp_nonneg _)
      _ = Real.exp ((3/2:ℝ)*z+(-7*z)*p) := by rw [Real.exp_add,Real.exp_mul (-7*z) p]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hp hz,hz])
  calc
    _ ≤ (μ*Real.exp ((3/2:ℝ)*z))*(L+T^(3/4:ℝ)*L^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = μ*(Real.exp ((3/2:ℝ)*z)*L^(1:ℝ))+
        (μ*T^(3/4:ℝ))*(Real.exp ((3/2:ℝ)*z)*L^(1/4:ℝ)) := by rw [Real.rpow_one]; ring
    _ ≤ μ*Real.exp (-(1/4:ℝ)*z)+(μ*T^(3/4:ℝ))*Real.exp (-(1/4:ℝ)*z) :=
      add_le_add (mul_le_mul_of_nonneg_left (moment 1 (by norm_num)) hμ.le)
        (mul_le_mul_of_nonneg_left (moment (1/4) le_rfl) (by positivity))
    _ ≤ Real.exp (-(1/4:ℝ)*z)+Real.exp (-(1/4:ℝ)*z) :=
      add_le_add (mul_le_of_le_one_left (Real.exp_nonneg _) hμ₁)
        (mul_le_of_le_one_left (Real.exp_nonneg _) clock)
    _ = _ := by ring

/-- The same estimate in the exact ENNReal factor used by the radial
margin assembly. Take L=2*r for the transported packet radius. -/
theorem first_packet_leading_radial_budget
    {z μ T L A : ℝ} (hz : 0 ≤ z) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hT : 0 ≤ T) (hClock : μ*T ≤ 1) (hL : 0 ≤ L) (hA₀ : 0 ≤ A)
    (hSupport : L ≤ Real.exp (-7*z)) (hA : A ≤ μ*Real.exp ((3/2:ℝ)*z)) :
    ENNReal.ofReal A*(ENNReal.ofReal L+
      (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal L)^(1/4:ℝ)) ≤
        ENNReal.ofReal (2*Real.exp (-(1/4:ℝ)*z)) := by
  simpa only [ENNReal.ofReal_mul hA₀,
    ENNReal.ofReal_add hL (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg hL _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hT (3/4:ℝ)),
    ENNReal.ofReal_rpow_of_nonneg hT (by norm_num : (0:ℝ) ≤ 3/4),
    ENNReal.ofReal_rpow_of_nonneg hL (by norm_num : (0:ℝ) ≤ 1/4)] using
    ENNReal.ofReal_le_ofReal (first_packet_leading_radial_factor_bound hz hμ hμ₁ hT hClock hL hSupport hA)

end ChaplyginBlowup.Seed
