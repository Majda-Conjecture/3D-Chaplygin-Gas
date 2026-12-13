import ChaplyginBlowup.SymmetricSlabGevreyWordNorm

/-! A fixed fraction of the Gevrey-2 radius pays for one spatial
derivative. The bound sums all three actual appended coordinate words. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

private theorem seed_weight_quarter_le_successor {r : ℝ} (hr : 0 < r) (m : ℕ) :
    seedGevreyWeight (r/4) m ≤ r⁻¹*seedGevreyWeight r (m+1) := by
  have hm : (m:ℝ)+1 ≤ (2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      have hp : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
      linarith only [ih,hp]
  have hSq : ((m:ℝ)+1)^2 ≤ (4:ℝ)^m := by
    calc
      _ ≤ ((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) hm 2
      _ = _ := by rw [← pow_mul,Nat.mul_comm m 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  have he : seedGevreyWeight (r/4) m =
      (((m:ℝ)+1)^2 / 4^m)*(r⁻¹*seedGevreyWeight r (m+1)) := by
    simp only [seedGevreyWeight,div_pow,pow_succ r,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
    field_simp [hr.ne',OpenAIWord.factorial_cast_ne_zero m,show (m:ℝ)+1 ≠ 0 by positivity]
    <;> ring
  rw [he]
  exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hr.le)
    (OpenAIWord.weight_pos hr _).le) ((div_le_one (by positivity)).2 hSq)

theorem seedWordPartial_gradient_at_quarter_radius {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (N : ℕ) (U : List (Fin 3) → E) :
    (∑ i : Fin 3, seedWordPartial (r/4) N (fun l => U (l++[i]))) ≤
      r⁻¹*seedWordPartial r (N+1) U := by
  let W := coordinateWordSum (fun l => ‖U l‖)
  have hW (m : ℕ) : 0 ≤ W m := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp only [seedWordPartial]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← coordinateWordSum_snoc (fun l => ‖U l‖)]
  change (∑ m ∈ range (N+1), seedGevreyWeight (r/4) m*W (m+1)) ≤
    r⁻¹*∑ m ∈ range (N+1+1), seedGevreyWeight r m*W m
  calc
    _ ≤ ∑ m ∈ range (N+1), r⁻¹*(seedGevreyWeight r (m+1)*W (m+1)) := by
      apply Finset.sum_le_sum
      intro m _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (seed_weight_quarter_le_successor hr m) (hW (m+1))
    _ ≤ _ := by
      rw [Finset.sum_range_succ' (f := fun m => seedGevreyWeight r m*W m),mul_add,Finset.mul_sum]
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le)
        (mul_nonneg (OpenAIWord.weight_pos hr 0).le (hW 0)))

end ChaplyginBlowup.Seed
