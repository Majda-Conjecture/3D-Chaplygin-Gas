import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The compact extension used for the composition estimate on the
range of the small sound-speed perturbation. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.Sobolev

private def reciprocalBump : ContDiffBump (0:ℝ) :=
  ⟨1/2,3/4,by norm_num,by norm_num⟩

def reciprocalDensityExtension (x : ℝ) : ℝ := reciprocalBump x*((1+x)⁻¹-1)

theorem reciprocalDensityExtension_eq {x : ℝ} (hx : |x| ≤ 1/2) :
    reciprocalDensityExtension x = (1+x)⁻¹-1 := by
  have hBall : x ∈ Metric.closedBall 0 reciprocalBump.rIn := by
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,reciprocalBump] using hx
  unfold reciprocalDensityExtension
  rw [reciprocalBump.one_of_mem_closedBall hBall,one_mul]

@[simp] theorem reciprocalDensityExtension_zero : reciprocalDensityExtension 0 = 0 := by
  rw [reciprocalDensityExtension_eq (by norm_num : |(0:ℝ)| ≤ 1/2)]
  norm_num

theorem reciprocalDensityExtension_smooth : ContDiff ℝ ∞ reciprocalDensityExtension := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = -1
  · subst x
    have outside : {y : ℝ | 3/4 < ‖y‖} ∈ 𝓝 (-1:ℝ) :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by norm_num [Real.norm_eq_abs])
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [outside] with y hy
    have hOut : reciprocalBump.rOut ≤ dist y 0 := by
      rw [dist_zero_right]
      exact hy.le
    change reciprocalBump y*((1+y)⁻¹-1) = 0
    rw [reciprocalBump.zero_of_le_dist hOut,zero_mul]
  · have h : 1+x ≠ 0 := by
      intro hz
      exact hx (by linarith only [hz])
    exact reciprocalBump.contDiff.contDiffAt.mul
      (((contDiffAt_const.add contDiffAt_id).inv h).sub contDiffAt_const)

theorem reciprocalDensityExtension_compact : HasCompactSupport reciprocalDensityExtension :=
  reciprocalBump.hasCompactSupport.mul_right

theorem exists_reciprocalDensityExtension_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fderiv ℝ reciprocalDensityExtension) x‖ ≤ C := by
  have smooth := (contDiff_infty_iff_fderiv.mp reciprocalDensityExtension_smooth).2
  have compact := reciprocalDensityExtension_compact.fderiv (𝕜 := ℝ)
  have bounded (i : ℕ) : ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ i (fderiv ℝ reciprocalDensityExtension) x‖ ≤ B := by
    have cont := smooth.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)
    obtain ⟨B,hB⟩ := cont.norm.bddAbove_range_of_hasCompactSupport (compact.iteratedFDeriv i).norm
    exact ⟨B,fun x => hB (mem_range_self x)⟩
  choose B ball using bounded
  let C := 1+∑ i ∈ Finset.range (m+1), |B i|
  have hS : 0 ≤ ∑ i ∈ Finset.range (m+1), |B i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C,le_add_of_nonneg_right hS,?_⟩
  intro i hi x
  refine (ball i x).trans ((le_abs_self _).trans (?_ : |B i| ≤ C))
  exact (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)

end ChaplyginBlowup.Sobolev
