import ChaplyginBlowup.DerivativeWeightProduct
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Keep one order index for a spatial Leibniz sum and a prescribed
time split, including spatial order shifts already spent on the factors. -/

noncomputable section

open Finset
namespace ChaplyginBlowup.DerivativeWeight

private theorem choose_mul_le_combined_choose (m k i j : ℕ) :
    m.choose i * k.choose j ≤ (m+k).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun p : ℕ × ℕ => m.choose p.1 * k.choose p.2) (a := (i,j))
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl)

theorem sum_mixedLeibniz_split_weights_le {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (m k j p q : ℕ) (hj : j ≤ k) :
    (∑ i ∈ range (m+1), (k.choose j:ℝ)*(m.choose i:ℝ)*weight (i+j+p) A r*
      weight ((m-i)+(k-j)+q) A r) ≤ 3*weight (m+k+p+q) A r := by
  let n := m+k+p+q
  have hTime : k.choose j ≤ (k+p+q).choose (j+p) := by
    have hExtra : 1 ≤ (p+q).choose p := Nat.choose_pos (Nat.le_add_right p q)
    calc
      _ ≤ k.choose j * (p+q).choose p := Nat.le_mul_of_pos_right _ hExtra
      _ ≤ _ := by simpa only [Nat.add_assoc] using choose_mul_le_combined_choose k (p+q) j p
  have hCombined (i : ℕ) : m.choose i * k.choose j ≤ n.choose (i+j+p) := by
    calc
      _ ≤ m.choose i * (k+p+q).choose (j+p) := Nat.mul_le_mul_left _ hTime
      _ ≤ _ := by simpa only [n,Nat.add_assoc] using choose_mul_le_combined_choose m (k+p+q) i (j+p)
  have hW (d : ℕ) : 0 ≤ weight d A r := by unfold weight; positivity
  have hBound (i : ℕ) (hi : i ∈ range (m+1)) :
      (k.choose j:ℝ)*(m.choose i:ℝ)*weight (i+j+p) A r*weight ((m-i)+(k-j)+q) A r ≤
        weight n A r*((n.choose (i+j+p):ℝ)⁻¹) := by
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have ha : i+j+p ≤ n := by dsimp only [n]; omega
    have hb : (m-i)+(k-j)+q = n-(i+j+p) := by dsimp only [n]; omega
    have hc : (k.choose j:ℝ)*(m.choose i:ℝ) ≤ (n.choose (i+j+p):ℝ) := by
      rw [mul_comm]
      exact_mod_cast hCombined i
    rw [hb]
    calc
      _ ≤ (n.choose (i+j+p):ℝ)*weight (i+j+p) A r*weight (n-(i+j+p)) A r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hW _)) (hW _)
      _ ≤ ((n.choose (i+j+p):ℝ)⁻¹)*weight n A r :=
        choose_mul_weights_le ha hA hr hr le_rfl le_rfl
      _ = _ := mul_comm _ _
  have hSum : (∑ i ∈ range (m+1), ((n.choose (i+j+p):ℝ)⁻¹)) ≤
      ∑ a ∈ range (n+1), ((n.choose a:ℝ)⁻¹) := by
    let e : ℕ ↪ ℕ := ⟨fun i => i+j+p,fun _ _ h => Nat.add_right_cancel (Nat.add_right_cancel h)⟩
    have hSub : (range (m+1)).map e ⊆ range (n+1) := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
      have hm := mem_range.mp hu
      apply mem_range.mpr
      change u+j+p < n+1
      dsimp only [n]
      omega
    calc
      _ = ∑ i ∈ (range (m+1)).map e, ((n.choose i:ℝ)⁻¹) := by rw [sum_map]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
  calc
    _ ≤ ∑ i ∈ range (m+1), weight n A r*((n.choose (i+j+p):ℝ)⁻¹) := sum_le_sum hBound
    _ = weight n A r*(∑ i ∈ range (m+1), ((n.choose (i+j+p):ℝ)⁻¹)) := by rw [mul_sum]
    _ ≤ weight n A r*3 := mul_le_mul_of_nonneg_left
      (hSum.trans (sum_inv_choose_le_three n)) (hW n)
    _ = _ := mul_comm _ _

end ChaplyginBlowup.DerivativeWeight
