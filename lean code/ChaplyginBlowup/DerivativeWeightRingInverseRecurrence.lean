import ChaplyginBlowup.FrozenCoefficientJetForcingBound
import ChaplyginBlowup.TransverseParameterCarleman
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Differentiating the actual inverse identity gives a recurrence with
only strictly lower inverse orders. The order-sixteen weight is preserved. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.DerivativeWeight

variable {D R : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

set_option maxHeartbeats 12000000 in
theorem norm_iteratedFDerivWithin_ringInverse_le_weight_recurrence
    {S : Set D} (hS : UniqueDiffOn ℝ S) {x : D} (hx : x ∈ S)
    (G : D → R) (hG : ContDiffOn ℝ ∞ G S) (hUnit : ∀ y ∈ S, IsUnit (G y))
    {A B n₀ r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn₀ : 0 ≤ n₀) (hr : 0 < r)
    (hN : ‖Ring.inverse (G x)‖ ≤ n₀)
    (hJet : ∀ j > 0, ‖iteratedFDerivWithin ℝ j G S x‖ ≤ B*weight j A r) :
    ∀ m, ‖iteratedFDerivWithin ℝ m (fun y => Ring.inverse (G y)) S x‖ ≤
      2*n₀*‖(1:R)‖*weight m A (2*r*(1+n₀*B)) := by
  let N (y : D) := Ring.inverse (G y)
  let M := ContinuousLinearMap.mul ℝ R
  let L := -(M (N x))
  let f (y : D) := M (G y-G x) (N y)+(-1:R)
  have hNs : ContDiffOn ℝ ∞ N S := by
    intro y hy
    obtain ⟨u,hu⟩ := hUnit y hy
    have hInv := contDiffAt_ringInverse (𝕜 := ℝ) (R := R) (n := ∞) u
    have hInv' : ContDiffAt ℝ ∞ (Ring.inverse : R → R) (G y) := hu ▸ hInv
    exact hInv'.comp_contDiffWithinAt y (hG y hy)
  have hM : ‖M‖ ≤ 1 := by
    apply M.opNorm_le_bound zero_le_one
    intro a
    rw [one_mul]
    exact (M a).opNorm_le_bound (norm_nonneg a) fun b => norm_mul_le a b
  have hL : ‖L‖ ≤ n₀ := by
    rw [show ‖L‖ = ‖M (N x)‖ from norm_neg _]
    exact ((M (N x)).opNorm_le_bound (norm_nonneg _) (fun b => norm_mul_le (N x) b)).trans hN
  have hF : ContDiffOn ℝ ∞ f S :=
    ((M.contDiff.comp_contDiffOn (hG.sub contDiffOn_const)).clm_apply hNs).add contDiffOn_const
  have hEq : EqOn (L ∘ f) N S := by
    intro y hy
    have hLeft : N x*G x = 1 := Ring.inverse_mul_cancel (G x) (hUnit x hx)
    have hRight : G y*N y = 1 := Ring.mul_inverse_cancel (G y) (hUnit y hy)
    change -(N x*((G y-G x)*N y+(-1))) = N y
    rw [sub_mul,hRight,sub_add_eq_add_sub,add_neg_cancel,zero_sub,mul_neg,neg_neg,← mul_assoc,hLeft,one_mul]
  apply Ray.transverseParameterCarleman_of_leibniz hn₀ hB (norm_nonneg (1:R)) hA hr
  intro m
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hFbound := norm_iteratedFDerivWithin_frozen_bilinear_forcing_le M hM hS hx hG hNs
    (contDiffOn_const (c := (-1:R)) : ContDiffOn ℝ ∞ (fun _ : D => (-1:R)) S) m
  have hDirect : ‖iteratedFDerivWithin ℝ m (fun _ : D => (-1:R)) S x‖ ≤ ‖(1:R)‖*weight m A r := by
    cases m with
    | zero => simp [weight]
    | succ m =>
      simp only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero m),Pi.zero_apply,norm_zero]
      unfold weight
      positivity
  rw [← iteratedFDerivWithin_congr hEq hx, L.iteratedFDerivWithin_comp_left (hF x hx) hS hx hm]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ hn₀)
  refine hFbound.trans (add_le_add hDirect ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ (m.choose (j+1):ℝ)*(B*weight (j+1) A r)*‖iteratedFDerivWithin ℝ (m-(j+1)) N S x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJet _ (Nat.succ_pos j)) (Nat.cast_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

end ChaplyginBlowup.DerivativeWeight
