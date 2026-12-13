import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.PhysicalGradientFrobenius
import ChaplyginBlowup.SecondPacketActivationScales

/-! At a positive layer the compression uses its actual slow-time delay.
One threshold absorbs the preceding center matrix and a unit perturbation
at all positive layer numbers. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem eventually_outer_positive_activation_remainder {ζ : ℝ} (hζ : 0 < ζ) (B : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ cost : ℝ} (_hμ : 0 < μ) {j q : ℕ}
      {parent : ExactOuterLayer μ z (j+1)} {child : ExactOuterLayer μ z (j+2)},
    ExactOuterLayerUpdate q B cost parent child →
    ⟪child.normal,child.parentGradient child.normal⟫_ℝ ≤ -(40*(μ*child.target-μ*parent.target))⁻¹ →
    ∀ E : Space →L[ℝ] Space, ‖E‖ ≤ 1 →
      ⟪(child.parentGradient+E) child.normal,child.normal⟫_ℝ ≤ -1 ∧
      ‖child.parentGradient+E‖ ≤ ζ*outerShearSize z (j+2) ∧
      spatialMatrixFrobeniusNorm (child.parentGradient+E) ≤ ζ*outerShearSize z (j+2) := by
  obtain ⟨z₀,_,window⟩ := exists_exact_outer_next_packet_window_threshold
  obtain ⟨z₁,_,dyadic⟩ := exists_outerSlowWidth_dyadic_threshold
  filter_upwards [eventually_ge_atTop z₀,eventually_ge_atTop z₁,
    eventually_ge_atTop (2*(B+1)/ζ),eventually_first_child_activation_scales (ζ := 1) zero_lt_one]
    with z hz₀ hz₁ large scales
  intro μ cost hμ j q parent child step compression E hE
  have hz : 2 ≤ z := (by norm_num : (2:ℝ) ≤ 3).trans scales.1
  have oneZ := one_le_two.trans hz
  have small (i : ℕ) : outerSlowWidth z i ≤ outerSlowWidth z 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (dyadic z hz₁ i).trans ((half_le_self (outerSlowWidth_pos oneZ i).le).trans ih)
  have target : child.target = parent.nextPacketTarget := step.nextTarget
  obtain ⟨advance,_,upper,_⟩ := window hμ hz₀ parent
  let delay := μ*child.target-μ*parent.target
  have positive : 0 < delay := by
    change 0 < μ*child.target-μ*parent.target
    rw [target,← mul_sub]
    exact mul_pos hμ (sub_pos.mpr advance)
  have delayLe : delay ≤ outerSlowWidth z 0 := calc
    _ = (parent.nextPacketTarget-parent.target)*μ := by unfold delay; rw [target]; ring
    _ ≤ 2*outerSlowWidth z (j+1) := (le_div_iff₀ hμ).mp upper
    _ ≤ outerSlowWidth z j := by linarith only [dyadic z hz₁ j]
    _ ≤ _ := small j
  have twice : 2 ≤ (40*delay)⁻¹ := scales.2.2.2.2.1.trans
    (inv_anti₀ (by positivity : 0 < 40*delay) (mul_le_mul_of_nonneg_left delayLe (by norm_num)))
  have signed : ⟪child.parentGradient child.normal,child.normal⟫_ℝ ≤ -2 :=
    (real_inner_comm _ _).le.trans (compression.trans (neg_le_neg twice))
  have eSign : ⟪E child.normal,child.normal⟫_ℝ ≤ 1 := calc
    _ ≤ ‖E child.normal‖*‖child.normal‖ := real_inner_le_norm _ _
    _ ≤ (‖E‖*‖child.normal‖)*‖child.normal‖ := mul_le_mul_of_nonneg_right (E.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by simpa only [child.normalUnit,mul_one] using hE
  obtain ⟨_,matrix,_,_⟩ := step.peak
  have cap := (norm_add_le child.parentGradient E).trans (add_le_add matrix hE)
  have grow (n : ℕ) : z ≤ outerFastScale z n := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (le_self_pow₀ (oneZ.trans ih) (by decide : (2:ℕ) ≠ 0))
  let s := outerFastScale z j
  have s₂ : 2 ≤ s := hz.trans (grow j)
  have expOne : 1 ≤ Real.exp s := Real.one_le_exp ((by norm_num : (0:ℝ) ≤ 2).trans s₂)
  have ratio : 2*(B+1)/ζ ≤ Real.exp (s^2-s) := calc
    _ ≤ s := large.trans (grow j)
    _ ≤ s^2-s := by nlinarith only [mul_nonneg (sub_nonneg.mpr s₂) ((by norm_num : (0:ℝ) ≤ 2).trans s₂)]
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have paid : 2*(B*outerShearSize z (j+1)+1) ≤ ζ*outerShearSize z (j+2) := calc
    _ ≤ 2*(B+1)*Real.exp s := by change 2*(B*Real.exp s+1) ≤ _; linarith only [expOne]
    _ ≤ (Real.exp (s^2-s)*ζ)*Real.exp s := mul_le_mul_of_nonneg_right ((div_le_iff₀ hζ).mp ratio) (Real.exp_nonneg _)
    _ = ζ*Real.exp (s^2) := by rw [mul_comm _ ζ,mul_assoc,← Real.exp_add,sub_add_cancel]
  refine ⟨?_,by linarith only [norm_nonneg (child.parentGradient+E),cap,paid],
    (spatialMatrixFrobeniusNorm_le_two_opNorm _).trans ((mul_le_mul_of_nonneg_left cap zero_le_two).trans paid)⟩
  rw [add_apply,inner_add_left]
  linarith only [signed,eSign]

end ChaplyginBlowup.Seed
