import ChaplyginBlowup.OuterSeedFrequencyCost
import ChaplyginBlowup.RadialPowerEnvelope

/-! Both radial moments of the Newton part of the seed gradient use the
same physical weight radius as its closed-time estimate. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem outer_seed_radial_correction_moments {a T R err allowance : ℝ}
    (ha : 1 < a) (hT : 0 ≤ T) (hR : 0 < R) (hTR : T ≤ R)
    (he : 0 ≤ err) (hpaid : R*err ≤ allowance) :
    let B := (3*err) • radialPowerEnvelope a R
    let ν := volume.restrict (Ioi (0:ℝ))
    let C₁ := 1+(a-1)⁻¹
    let C₄ := (1+(4*a-1)⁻¹)^(1/4:ℝ)
    IntegrableOn B (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), B r)+T^(3/4:ℝ)*(eLpNorm B 4 ν).toReal ≤
        3*(C₁+C₄)*allowance := by
  intro B ν C₁ C₄
  have d : 0 ≤ 3*err := by positivity
  have u₁ : 0 ≤ C₁ := add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr ha.le))
  have v : 0 ≤ 1+(4*a-1)⁻¹ :=
    add_nonneg zero_le_one (inv_nonneg.mpr (by linarith only [ha]))
  have u₄ : 0 ≤ C₄ := Real.rpow_nonneg v _
  obtain ⟨finite,integral⟩ := radialPowerEnvelope_moment (a := a) (p := 1) hR
    (by simpa only [mul_one] using ha)
  simp only [Real.rpow_one,mul_one] at finite integral
  have one : (∫ r in Ioi (0:ℝ), B r) = 3*err*(R*C₁) := by
    change (∫ r in Ioi (0:ℝ), (3*err)*radialPowerEnvelope a R r) = _
    rw [integral_const_mul,integral]
  have four : (eLpNorm B 4 ν).toReal = (3*err)*(R^(1/4:ℝ)*C₄) := by
    have h := eLpNorm_radialPowerEnvelope (a := a) (p := 4) hR (by norm_num)
      (by rw [ENNReal.toReal_ofNat]; linarith only [ha])
    simp only [ENNReal.toReal_ofNat,mul_comm a 4] at h
    rw [show B = (3*err) • radialPowerEnvelope a R from rfl, eLpNorm_const_smul,
      Real.enorm_of_nonneg d,h,ENNReal.toReal_mul,ENNReal.toReal_ofReal d,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg hR.le v) _),Real.mul_rpow hR.le v]
  have ft : 0 ≤ (3*err)*(R^(1/4:ℝ)*C₄) :=
    mul_nonneg d (mul_nonneg (Real.rpow_nonneg hR.le _) u₄)
  have time := Real.rpow_le_rpow hT hTR (by norm_num : (0:ℝ) ≤ 3/4)
  refine ⟨finite.const_mul _,?_⟩
  rw [one,four]
  calc
    _ ≤ 3*err*(R*C₁)+R^(3/4:ℝ)*((3*err)*(R^(1/4:ℝ)*C₄)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right time ft)
    _ = 3*err*(R*C₁)+(R^(3/4:ℝ)*R^(1/4:ℝ))*(3*err*C₄) := by ring
    _ = (3*(C₁+C₄))*(R*err) := by
      rw [← Real.rpow_add hR,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpaid (mul_nonneg (by norm_num) (add_nonneg u₁ u₄))

end ChaplyginBlowup.Seed
