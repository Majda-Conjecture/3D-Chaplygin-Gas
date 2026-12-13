import ChaplyginBlowup.OuterScaleWidths

/-! At the first positive activation the old shear, inverse history
length and parent error fit any prescribed relative new-shear margin. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic

def FirstChildActivationScales (z ζ : ℝ) : Prop :=
  3 ≤ z ∧ 1 ≤ outerShearSize z 0 ∧ outerShearSize z 0 ≤ outerShearSize z 1 ∧
    (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 1 ∧
    2 ≤ (40*outerSlowWidth z 0)⁻¹ ∧
    2*(96*outerShearSize z 0+1) ≤ ζ*outerShearSize z 1

theorem eventually_first_child_activation_scales {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ z : ℝ in atTop, FirstChildActivationScales z ζ := by
  have small := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4000).eventually
    (Iio_mem_nhds (lt_min zero_lt_one (div_pos hζ (by norm_num : (0:ℝ) < 194))))
  filter_upwards [eventually_ge_atTop (3:ℝ),small] with z hz ratio
  have large : 80 ≤ z^4 := (by norm_num : (80:ℝ) ≤ 3^4).trans (pow_le_pow_left₀ (by norm_num) hz 4)
  have one : 1 ≤ z^4 := (by norm_num : (1:ℝ) ≤ 80).trans large
  have parent : 1 ≤ outerShearSize z 0 := one_le_pow₀ one
  have clockPower : z^4 ≤ (z^4)^498 := by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1 ≤ 498)
  have width : (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 0 := by
    change ((z^4)^498)⁻¹⁻¹ ≤ (z^4)^1000
    rw [inv_inv]
    exact pow_le_pow_right₀ one (by decide)
  have twice : 2 ≤ (40*outerSlowWidth z 0)⁻¹ := by
    change 2 ≤ (40*((z^4)^498)⁻¹)⁻¹
    rw [mul_inv_rev,inv_inv]
    linarith only [large.trans clockPower]
  have r : outerShearSize z 0/outerShearSize z 1 < min 1 (ζ/194) := by
    change (z^4)^1000/Real.exp z < _
    rw [← pow_mul]
    simpa only [Real.exp_neg,div_eq_mul_inv] using ratio
  have positive : 0 < outerShearSize z 1 := Real.exp_pos z
  have comparison := (div_lt_one positive).mp (r.trans_le (min_le_left _ _))
  have paid := (div_lt_iff₀ positive).mp (r.trans_le (min_le_right _ _))
  refine ⟨hz,parent,comparison.le,width.trans comparison.le,twice,?_⟩
  linarith only [paid,parent]

end ChaplyginBlowup.Acoustic
