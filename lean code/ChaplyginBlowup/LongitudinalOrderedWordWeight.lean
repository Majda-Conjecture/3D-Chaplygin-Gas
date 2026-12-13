import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.DerivativeWeightMixedLeibniz
import Mathlib.Data.Nat.Choose.Sum

/-! The slow coefficient has no angular coordinate. Count its mixed Leibniz
words before applying the manuscript's reciprocal-binomial estimate. -/
noncomputable section
namespace ChaplyginBlowup.DerivativeWeight

private theorem sum_partition_lengths {D E : Type*} [AddCommMonoid E] (l : List D)
    (f : ℕ → ℕ → E) :
    ((derivativePartitions l).map (fun p => f p.1.length p.2.length)).sum =
      ∑ q ∈ Finset.antidiagonal l.length, l.length.choose q.1 • f q.1 q.2 := by
  induction l generalizing f with
  | nil => simp [derivativePartitions]
  | cons d l ih =>
    simp only [derivativePartitions,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.length_cons]
    rw [ih (fun a b => f (a+1) b), ih (fun a b => f a (b+1))]
    rw [Finset.sum_antidiagonal_choose_succ_nsmul f l.length,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hq).symm]

/-- Uniform in the spatial, time and angular orders. Every angular
derivative stays on the remainder and consumes one order of its weight. -/
theorem ordered_partition_angle_weight_sum {D : Type*} (l : List D) (j : ℕ)
    {A R S : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    let parts := derivativePartitions l
    (∑ i : Fin parts.length, weight (parts.get i).1.length A R *
      weight ((parts.get i).2.length+j) A S) ≤ 3*weight (l.length+j) A (max R S) := by
  intro parts
  let n := l.length
  let H := max R S
  let f (a b : ℕ) := weight a A R * weight (b+j) A S
  have s : (∑ i : Fin parts.length, f (parts.get i).1.length (parts.get i).2.length) =
      ((derivativePartitions l).map (fun p => f p.1.length p.2.length)).sum := by
    calc
      _ = ((List.ofFn parts.get).map (fun p => f p.1.length p.2.length)).sum := by
        simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
      _ = _ := by rw [List.ofFn_get]
  change (∑ i : Fin parts.length, f (parts.get i).1.length (parts.get i).2.length) ≤ _
  rw [s,sum_partition_lengths,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => l.length.choose a • f a b) l.length]
  have Hpos : 0 ≤ H := hR.trans (le_max_left _ _)
  have mono (i : ℕ) {r : ℝ} (rp : 0 ≤ r) (rh : r ≤ H) : weight i A r ≤ weight i A H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp rh i)
      (sq_nonneg _)) (Real.exp_pos _).le
  calc
    (∑ i ∈ Finset.range (n+1), n.choose i • f i (n-i)) ≤
        ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*(weight i A H*weight (n-i+j) A H) := by
      apply Finset.sum_le_sum
      intro i _
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul (mono i hR (le_max_left _ _)) (mono (n-i+j) hS (le_max_right _ _))
        (by unfold weight; positivity) (by unfold weight; positivity)
    _ ≤ _ := by
      simpa only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_zero,Nat.add_zero,mul_assoc]
        using sum_mixedLeibniz_split_weights_le hA Hpos n 0 0 0 j le_rfl
end ChaplyginBlowup.DerivativeWeight
