import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Subtracting the coefficient at the differentiation point leaves exactly
the positive-order terms of the bilinear Leibniz bound. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup

variable {D V W X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 8500000 in
theorem norm_iteratedFDerivWithin_bilinear_sub_const_le
    (B : V →L[ℝ] W →L[ℝ] X) (hB : ‖B‖ ≤ 1) {S : Set D} (hS : UniqueDiffOn ℝ S) {x : D}
    (hx : x ∈ S) {a : D → V} {u : D → W}
    (ha : ContDiffOn ℝ ∞ a S) (hu : ContDiffOn ℝ ∞ u S) (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m (fun y => B (a y-a x) (u y)) S x‖ ≤
      ∑ j ∈ range m, (m.choose (j+1):ℝ)*‖iteratedFDerivWithin ℝ (j+1) a S x‖*
        ‖iteratedFDerivWithin ℝ (m-(j+1)) u S x‖ := by
  let δ : D → V := a-fun _ => a x
  have hδ : ContDiffOn ℝ ∞ δ S := ha.sub contDiffOn_const
  have hm (k : ℕ) : (k:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hδ hu hS hx (hm m) hB
  have hPos (j : ℕ) :
      iteratedFDerivWithin ℝ (j+1) δ S x = iteratedFDerivWithin ℝ (j+1) a S x := by
    change iteratedFDerivWithin ℝ (j+1) (a-fun _ => a x) S x = _
    rw [iteratedFDerivWithin_sub_apply ((ha x hx).of_le (hm (j+1))) contDiffWithinAt_const hS hx,
      iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,sub_zero]
  have hZero : ‖iteratedFDerivWithin ℝ 0 δ S x‖ = 0 := by
    rw [norm_iteratedFDerivWithin_zero]
    change ‖a x-a x‖ = 0
    rw [sub_self,norm_zero]
  rw [sum_range_succ',hZero,mul_zero,zero_mul,add_zero] at h
  change ‖iteratedFDerivWithin ℝ m (fun y => B (δ y) (u y)) S x‖ ≤ _
  simpa only [hPos] using h

end ChaplyginBlowup
