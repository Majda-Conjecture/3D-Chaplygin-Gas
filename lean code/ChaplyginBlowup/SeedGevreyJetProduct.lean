import ChaplyginBlowup.SymmetricSlabGevreyWordNorm
import ChaplyginBlowup.OrderedJetProduct

/-! The inhomogeneous terms in the seed's differentiated mean equation
use the same OpenAI Gevrey convolution without a derivative shift. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 4800000 in
theorem seedWordPartial_orderedJetProduct_le {r : ℝ} (hr : 0 < r) (N : ℕ)
    (A : Word → L² →L[ℝ] L²) (U : Word → L²) :
    seedWordPartial r N (orderedJetProduct A U) ≤
      seedWordPartial r N A*seedWordPartial r N U := by
  let a := coordinateWordSum (fun l => ‖A l‖)
  let b := coordinateWordSum (fun l => ‖U l‖)
  have ha (n : ℕ) : 0 ≤ a n := by
    unfold a coordinateWordSum
    exact Finset.sum_nonneg fun I _ => norm_nonneg (A (List.ofFn I))
  have hb (n : ℕ) : 0 ≤ b n := by
    unfold b coordinateWordSum
    exact Finset.sum_nonneg fun I _ => norm_nonneg (U (List.ofFn I))
  have hPart (m : ℕ) :
      coordinateWordSum (fun l => ‖orderedJetProduct A U l‖) m ≤
        ∑ j ∈ range (m+1), (m.choose j:ℝ)*a j*b (m-j) := by
    let R (l : Word) := ((commutatorPartitions l).map (fun p => A p.1 (U p.2))).sum
    have hTerm (l : Word) : ‖orderedJetProduct A U l‖ ≤ ‖A []‖*‖U l‖+‖R l‖ := by
      have he : orderedJetProduct A U l = A [] (U l)+R l :=
        sum_derivativePartitions_principalTerm l (fun j k => A j (U k))
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ((A []).le_opNorm (U l)) le_rfl)
    have ha₀ : a 0 = ‖A []‖ := by simp [a,coordinateWordSum]
    have hC := commutator_coordinateWordSum_le (fun l => ‖A l‖) (fun l => ‖U l‖)
      (fun j k => A j (U k)) m (fun j _ k => (A j).le_opNorm (U k))
    calc
      _ ≤ ∑ I : Fin m → Fin 3, (‖A []‖*‖U (List.ofFn I)‖+‖R (List.ofFn I)‖) :=
        Finset.sum_le_sum fun I _ => hTerm (List.ofFn I)
      _ = ‖A []‖*b m+∑ I : Fin m → Fin 3, ‖R (List.ofFn I)‖ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum] <;> rfl
      _ ≤ _ := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,ha₀,Nat.sub_zero]
        exact (add_le_add le_rfl hC).trans_eq (add_comm _ _)
  calc
    _ ≤ ∑ m ∈ range (N+1), seedGevreyWeight r m *
        (∑ j ∈ range (m+1), (m.choose j:ℝ)*a j*b (m-j)) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hPart m) (OpenAIWord.weight_pos hr m).le
    _ ≤ _ := by
      simp only [Finset.mul_sum,mul_assoc]
      simpa only [seedWordPartial,a,b,mul_assoc] using OpenAIWord.unshifted_product_sum r hr N a b ha hb

theorem seedWordPartial_add_le {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (N : ℕ) (U V : Word → E) :
    seedWordPartial r N (fun l => U l+V l) ≤ seedWordPartial r N U+seedWordPartial r N V := by
  simp only [seedWordPartial,← Finset.sum_add_distrib,← mul_add]
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (OpenAIWord.weight_pos hr m).le
  simp only [coordinateWordSum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => norm_add_le _ _

theorem seedWordPartial_finsetSum_le {E ι : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (N : ℕ) (s : Finset ι) (U : ι → Word → E) :
    seedWordPartial r N (fun l => ∑ i ∈ s, U i l) ≤ ∑ i ∈ s, seedWordPartial r N (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seedWordPartial,coordinateWordSum]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (seedWordPartial_add_le hr N _ _).trans (add_le_add le_rfl ih)

theorem seedWordPartial_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (N : ℕ) (c : ℝ) (U : Word → E) :
    seedWordPartial r N (fun l => c • U l) = |c| * seedWordPartial r N U := by
  let W := coordinateWordSum (fun l => ‖U l‖)
  calc
    _ = ∑ m ∈ range (N+1), |c| * (seedGevreyWeight r m*W m) := by
      unfold seedWordPartial
      apply Finset.sum_congr rfl
      intro m _
      simp only [W,coordinateWordSum,norm_smul,Real.norm_eq_abs,← Finset.mul_sum]
      ring
    _ = _ := by simp only [seedWordPartial,W,Finset.mul_sum]

end ChaplyginBlowup.Seed
