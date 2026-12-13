import ChaplyginBlowup.OpenAIGeometry.GevreyComposition

/-! Count the ordered Faà di Bruno partitions using the Euler
factorial sum. This estimate is shared by coefficient composition
and by the differentiated flow equation. -/

noncomputable section

open Finset OrderedFinpartition

namespace ChaplyginBlowup

/-- The partition count is controlled by the already proved factorial
sum from the Euler formalization. -/
theorem card_flowPartitions_le (n : ℕ) :
    (Fintype.card (OrderedFinpartition n):ℝ) ≤ (3:ℝ)^n*(n.factorial:ℝ)^2 := by
  have hFactorial (m : ℕ) : (1:ℝ) ≤ (m.factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)
  have hW (c : OrderedFinpartition n) : 1 ≤ EulerGevreyComposition.partitionWeight 1 c := by
    simp only [EulerGevreyComposition.partitionWeight,one_pow,one_mul]
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (hFactorial c.length)
      (Finset.one_le_prod fun i _ => hFactorial (c.partSize i))
  calc
    _ = ∑ _c : OrderedFinpartition n, (1:ℝ) := by simp
    _ ≤ EulerGevreyComposition.partitionSum n 1 := sum_le_sum (fun c _ => hW c)
    _ ≤ _ := by simpa only [one_add_one_eq_two,show (1:ℝ)+2 = 3 by norm_num] using
      EulerGevreyComposition.partitionSum_le n 1 zero_le_one

theorem card_flowPartitions_le_exp (n : ℕ) :
    (Fintype.card (OrderedFinpartition n):ℝ) ≤ Real.exp (2*(n:ℝ)+2*(n:ℝ)^2) := by
  have h₃ : (3:ℝ) ≤ Real.exp 2 := by
    simpa only [show (2:ℝ)+1 = 3 by norm_num] using Real.add_one_le_exp 2
  have hn : (n:ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n:ℝ)]
  have hFact : (n.factorial:ℝ) ≤ Real.exp ((n:ℝ)*(n:ℝ)) := calc
    _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (Real.exp (n:ℝ))^n := pow_le_pow_left₀ (Nat.cast_nonneg n) hn n
    _ = _ := (Real.exp_nat_mul (n:ℝ) n).symm
  calc
    _ ≤ (3:ℝ)^n*(n.factorial:ℝ)^2 := card_flowPartitions_le n
    _ ≤ Real.exp ((n:ℝ)*2)*(Real.exp ((n:ℝ)*(n:ℝ)))^2 := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h₃ n)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hFact 2) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring

end ChaplyginBlowup
