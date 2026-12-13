import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution
import ChaplyginBlowup.SeedGevreyWordProducts

/-! The weighted sum and the individual genuine coordinate derivatives
have the same order convention. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E]

def seedWordPartial (r : ℝ) (N : ℕ) (Y : List (Fin 3) → E) : ℝ :=
  ∑ m ∈ range (N+1), seedGevreyWeight r m * coordinateWordSum (fun l => ‖Y l‖) m

theorem seedWordPartial_le_of_pointwise_norm_le {r : ℝ} (hr : 0 < r) (N : ℕ)
    {U V : List (Fin 3) → E} (h : ∀ l, ‖U l‖ ≤ ‖V l‖) :
    seedWordPartial r N U ≤ seedWordPartial r N V :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun l _ => h (List.ofFn l)) (OpenAIWord.weight_pos hr _).le

theorem seedWordPartial_le_of_norm_le_through {r : ℝ} (hr : 0 < r) (N : ℕ)
    {U V : List (Fin 3) → E} (h : ∀ l, l.length ≤ N → ‖U l‖ ≤ ‖V l‖) :
    seedWordPartial r N U ≤ seedWordPartial r N V := by
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (OpenAIWord.weight_pos hr m).le
  apply Finset.sum_le_sum
  intro l _
  exact h (List.ofFn l) (by simpa only [List.length_ofFn,Nat.lt_succ_iff] using Finset.mem_range.mp hm)

theorem seedWordPartial_mono_order {r : ℝ} (hr : 0 < r) {m N : ℕ} (hm : m ≤ N)
    (U : List (Fin 3) → E) : seedWordPartial r m U ≤ seedWordPartial r N U :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    (fun l _ _ => mul_nonneg (OpenAIWord.weight_pos hr l).le (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem seedWordPartial_mono_radius {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (N : ℕ)
    (Y : List (Fin 3) → E) : seedWordPartial r N Y ≤ seedWordPartial R N Y := by
  unfold seedWordPartial
  apply Finset.sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hr hR m) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem le_div_weight_of_seedWordPartial {r M : ℝ} (hr : 0 < r) (l : List (Fin 3))
    (Y : List (Fin 3) → E) (h : seedWordPartial r l.length Y ≤ M) :
    ‖Y l‖ ≤ M/seedGevreyWeight r l.length := by
  let I : Fin l.length → Fin 3 := l.get
  have hI : List.ofFn I = l := List.ofFn_get l
  have hb : ‖Y (List.ofFn I)‖ ≤ coordinateWordSum (fun l => ‖Y l‖) l.length := by
    unfold coordinateWordSum
    exact Finset.single_le_sum (fun i _ => norm_nonneg (Y (List.ofFn i))) (Finset.mem_univ I)
  rw [hI] at hb
  have hw (m : ℕ) : 0 < seedGevreyWeight r m := OpenAIWord.weight_pos hr m
  apply (le_div_iff₀ (hw l.length)).2
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hb (hw _).le).trans
  apply le_trans _ h
  have hNon (m : ℕ) : 0 ≤ seedGevreyWeight r m * coordinateWordSum (fun w => ‖Y w‖) m :=
    mul_nonneg (hw m).le (Finset.sum_nonneg fun (w : Fin m → Fin 3) _ => norm_nonneg (Y (List.ofFn w)))
  exact Finset.single_le_sum (fun m _ => hNon m) (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem seedWordPartial_tendsto (r : ℝ) (N : ℕ)
    (Y : ℕ → List (Fin 3) → E) (Z : List (Fin 3) → E)
    (h : ∀ l, Tendsto (fun n => Y n l) atTop (𝓝 (Z l))) :
    Tendsto (fun n => seedWordPartial r N (Y n)) atTop (𝓝 (seedWordPartial r N Z)) := by
  unfold seedWordPartial coordinateWordSum
  exact tendsto_finsetSum _ fun m _ => (tendsto_finsetSum _ fun i _ => (h (List.ofFn i)).norm).const_mul _

end ChaplyginBlowup.Seed
