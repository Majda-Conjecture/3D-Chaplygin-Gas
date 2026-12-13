import ChaplyginBlowup.DerivativeWeight
import ChaplyginBlowup.OpenAIGeometry.GevreyComposition
import Mathlib.Algebra.Ring.GeomSum

/-! The order-sixteen exponential weight for each term of the
Faà di Bruno formula. -/

noncomputable section

open Set EulerGevreyComposition
open scoped ContDiff

namespace ChaplyginBlowup.DerivativeWeight

private theorem pow_sub_one_le_geom {x M : ℝ} (hx : 1 ≤ x) (hM : x ≤ M) (p : ℕ) :
    x^p-1 ≤ (x-1)*∑ i ∈ Finset.range p, M^i := by
  rw [← geom_sum_mul x p, mul_comm (∑ i ∈ Finset.range p, x^i)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx)
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (zero_le_one.trans hx) hM i

set_option maxHeartbeats 4500000 in
theorem composition_power_budget {m r : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) (hSum : (∑ i, d i) = m) :
    (r:ℝ)^16+(∑ i, (d i:ℝ)^16) ≤ (m:ℝ)^16+(r:ℝ) := by
  by_cases hr : r = 0
  · subst r
    simp at hSum
    subst m
    simp
  have hr₁ : (1:ℝ) ≤ r := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hD (i : Fin r) : (1:ℝ) ≤ d i := by
    exact_mod_cast Nat.succ_le_iff.mpr (hd i)
  let N := (m:ℝ)-(r:ℝ)+1
  have hS : (∑ i, ((d i:ℝ)-1)) = N-1 := by
    rw [Finset.sum_sub_distrib,← Nat.cast_sum,hSum]
    simp [N]
  have hPos : 0 ≤ N-1 := by
    rw [← hS]
    exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hD i))
  have hDN (i : Fin r) : (d i:ℝ) ≤ N := by
    have h := Finset.single_le_sum (f := fun j : Fin r => (d j:ℝ)-1)
      (fun j _ => sub_nonneg.mpr (hD j)) (Finset.mem_univ i)
    rw [hS] at h
    linarith only [h]
  have hParts : (∑ i, (d i:ℝ)^16)-(r:ℝ) ≤ N^16-1 := by
    have hFactor : (∑ i, ((d i:ℝ)-1)*∑ k ∈ Finset.range 16, N^k) = N^16-1 := by
      rw [← Finset.sum_mul,hS,mul_comm,geom_sum_mul]
    have he : (∑ i, ((d i:ℝ)^16-1)) = (∑ i, (d i:ℝ)^16)-(r:ℝ) := by simp [Finset.sum_sub_distrib]
    have h' := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun i _ => pow_sub_one_le_geom (hD i) (hDN i) 16)
    rwa [he,hFactor] at h'
  have hR : (r:ℝ) ≤ m := by dsimp only [N] at hPos; linarith only [hPos]
  have hN : N ≤ m := by dsimp only [N]; linarith only [hr₁]
  have hPacked := add_le_add (pow_sub_one_le_geom hr₁ hR 16)
    (pow_sub_one_le_geom (show 1 ≤ N by linarith only [hPos]) hN 16)
  rw [← add_mul,show (r:ℝ)-1+(N-1) = (m:ℝ)-1 by dsimp only [N]; ring,
    mul_comm ((m:ℝ)-1),geom_sum_mul] at hPacked
  linarith only [hParts,hPacked]

theorem composition_exponential_budget {m r : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) (hSum : (∑ i, d i) = m) {A : ℝ} (hA : 0 ≤ A) :
    Real.exp (A*(r:ℝ)^16)*(∏ i, Real.exp (A*(d i:ℝ)^16)) ≤
      Real.exp (A*(m:ℝ)^16)*(Real.exp A)^m := by
  have hR : r ≤ m := by
    rw [← hSum]
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hd i
  have hPow := (composition_power_budget d hd hSum).trans
    (add_le_add le_rfl (Nat.cast_le.mpr hR))
  rw [← Real.exp_sum,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  rw [← mul_add,← mul_comm A (m:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left hPow hA

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 11500000 in
theorem composition_partitionWeights_le (m : ℕ)
    {A C D R S : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (∑ c : OrderedFinpartition m, (C*weight c.length A S)*
      ∏ i, D*weight (c.partSize i) A R) ≤ C*weight m A (R*(D*S+2)*Real.exp A) := by
  let e := Real.exp (A*(m:ℝ)^16)*(Real.exp A)^m
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hTerm (c : OrderedFinpartition m) :
      (C*weight c.length A S)*(∏ i, D*weight (c.partSize i) A R) ≤
        (C*R^m*e)*partitionWeight (D*S) c := by
    have hF : 0 ≤ C*R^m*partitionWeight (D*S) c :=
      mul_nonneg (by positivity) (partitionWeight_nonneg _ (mul_nonneg hD hS) c)
    calc
      _ = ((C*S^c.length*(c.length.factorial:ℝ)^2)*
          (∏ i, D*R^(c.partSize i)*((c.partSize i).factorial:ℝ)^2))*
          (Real.exp (A*(c.length:ℝ)^16)*(∏ i, Real.exp (A*(c.partSize i:ℝ)^16))) := by
        simp only [weight, Finset.prod_mul_distrib]
        ring
      _ ≤ (C*R^m*partitionWeight (D*S) c)*e := by
        rw [partition_bound_factorization]
        exact mul_le_mul_of_nonneg_left (composition_exponential_budget _ c.partSize_pos (sum_partSize c) hA) hF
      _ = _ := by ring
  calc
    _ ≤ ∑ c : OrderedFinpartition m, (C*R^m*e)*partitionWeight (D*S) c :=
      Finset.sum_le_sum (fun c _ => hTerm c)
    _ = C*R^m*e*partitionSum m (D*S) := by rw [partitionSum,Finset.mul_sum]
    _ ≤ C*R^m*e*((D*S+2)^m*(m.factorial:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (partitionSum_le m _ (mul_nonneg hD hS))
        (mul_nonneg (mul_nonneg hC (pow_nonneg hR m)) he)
    _ = _ := by simp only [weight,e,mul_pow]; ring

set_option maxHeartbeats 11500000 in
theorem norm_taylorComp_le_derivativeWeight
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    (m : ℕ) {A C D R S : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hq : ∀ j ≤ m, ‖q j‖ ≤ C*weight j A S)
    (hp : ∀ j, 0 < j → j ≤ m → ‖p j‖ ≤ D*weight j A R) :
    ‖q.taylorComp p m‖ ≤ C*weight m A (R*(D*S+2)*Real.exp A) := by
  have hTerm (c : OrderedFinpartition m) : ‖q.compAlongOrderedFinpartition p c‖ ≤
      (C*weight c.length A S)*(∏ i, D*weight (c.partSize i) A R) := by
    calc
      _ ≤ ‖q c.length‖*(∏ i, ‖p (c.partSize i)‖) :=
        c.norm_compAlongOrderedFinpartition_le (q c.length) (fun i => p (c.partSize i))
      _ ≤ _ := mul_le_mul (hq _ c.length_le)
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hp _ (c.partSize_pos i) (c.partSize_le i)))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by unfold weight; positivity)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hTerm c).trans
    (composition_partitionWeights_le m hA hC hD hR hS))

theorem norm_iteratedFDerivWithin_comp_le_weight {f : E → F} {g : F → G}
    {s : Set E} {t : Set F} {x : E} (hx : x ∈ s)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hst : MapsTo f s t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    {A C D R S : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hG : ∀ n, ‖iteratedFDerivWithin ℝ n g t (f x)‖ ≤ C*weight n A S)
    (hF : ∀ n, 0 < n → ‖iteratedFDerivWithin ℝ n f s x‖ ≤ D*weight n A R)
    (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m (g ∘ f) s x‖ ≤ C*weight m A (R*(D*S+2)*Real.exp A) := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [iteratedFDerivWithin_comp (hg (f x) (hst hx)) (hf x hx) ht hs hx hst hm]
  exact norm_taylorComp_le_derivativeWeight _ _ m hA hC hD hR hS
    (fun j _ => hG j) (fun j hj _ => hF j hj)

end ChaplyginBlowup.DerivativeWeight
