import ChaplyginBlowup.GevreyFiniteCommutator
import Mathlib.Data.Nat.Choose.Cast

/-!
Factorial convolution estimates adapted from Euler/EulerProof.lean
at revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
(EulerPacketWeights and EulerWeightedConvolution, MIT).
Only the existing Chaplygin weight is substituted. The estimate
controls the transport loss by the state energy at the same cutoff.
See ThirdParty/OpenAI-LICENSE.txt.
-/

noncomputable section

open Finset
open ChaplyginBlowup.Seed

namespace ChaplyginBlowup.OpenAIWord

theorem weight_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : 0 < seedGevreyWeight ρ n := by
  unfold seedGevreyWeight
  positivity

theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
  exact_mod_cast n.factorial_ne_zero

/-- The binomial gain that compensates a Gevrey-2 derivative in a non-top commutator. -/
theorem choose_add_lower (j l : ℕ) (hl : 1 ≤ l) :
    j + 1 ≤ (j + l).choose l := by
  rw [← Nat.choose_symm_add]
  have h := Nat.choose_le_choose j (Nat.add_le_add_left hl j)
  simpa only [Nat.choose_succ_self_right] using h

/-- Equation (19)'s external-commutator ratio. -/
theorem external_commutator_ratio (ρ : ℝ) (hρ : ρ ≠ 0) (j l : ℕ) :
    seedGevreyWeight ρ (j + l) * ((j + l).choose l : ℝ) /
        (seedGevreyWeight ρ l * ((j + 1 : ℕ) : ℝ) * seedGevreyWeight ρ (j + 1)) =
      ρ⁻¹ * ((j + 1 : ℕ) : ℝ) / ((j + l).choose l : ℝ) := by
  rw [Nat.cast_choose ℝ (Nat.le_add_left l j)]
  simp only [Nat.add_sub_cancel_right]
  unfold seedGevreyWeight
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_add, pow_one]
  field_simp [factorial_cast_ne_zero, hρ]

/-- The non-top ratio in (19) is at most the inverse radius, with no order loss. -/
theorem external_commutator_ratio_le (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ)
    (hl : 1 ≤ l) :
    seedGevreyWeight ρ (j + l) * ((j + l).choose l : ℝ) /
        (seedGevreyWeight ρ l * ((j + 1 : ℕ) : ℝ) * seedGevreyWeight ρ (j + 1)) ≤ ρ⁻¹ := by
  rw [external_commutator_ratio ρ hρ.ne' j l]
  have hp : (0 : ℝ) < ((j + l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left l j)
  have hb : ((j + 1 : ℕ) : ℝ) ≤ ((j + l).choose l : ℝ) := by
    exact_mod_cast choose_add_lower j l hl
  exact (div_le_iff₀ hp).2 (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hρ.le))

theorem triangular_sum_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, a (l + 1) * b (n - l)) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
  let e : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2 + 1, p.1 - p.2)
  have hinj : Set.InjOn e ((range (N + 1)).sigma range) := by
    rintro ⟨n, l⟩ hx ⟨n', l'⟩ hy h
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hl : l < n := mem_range.mp hx'.2
    have hl' : l' < n' := mem_range.mp hy'.2
    have heq : l + 1 = l' + 1 ∧ n - l = n' - l' := Prod.mk.inj h
    have hll : l = l' := by omega
    have hnn : n = n' := by omega
    subst l'
    subst n'
    rfl
  have himg : Finset.image e ((range (N + 1)).sigma range) ⊆
      (range (N + 1)) ×ˢ (range (N + 1)) := by
    intro p hp
    obtain ⟨⟨n, l⟩, hx, rfl⟩ := mem_image.mp hp
    have hx' := mem_sigma.mp hx
    have hn := mem_range.mp hx'.1
    have hl := mem_range.mp hx'.2
    change n < N + 1 at hn
    change l < n at hl
    simp only [e, mem_product, mem_range]
    omega
  calc
    _ = ∑ p ∈ (range (N + 1)).sigma range, a (p.2 + 1) * b (p.1 - p.2) :=
      sum_sigma' _ _ _
    _ = ∑ p ∈ image e ((range (N+1)).sigma range), a p.1*b p.2 :=
      (sum_image (f := fun p => a p.1*b p.2) hinj).symm
    _ ≤ ∑ p ∈ (range (N + 1)) ×ˢ (range (N + 1)), a p.1 * b p.2 :=
      sum_le_sum_of_subset_of_nonneg himg (fun p _ _ => mul_nonneg (ha p.1) (hb p.2))
    _ = _ := by rw [sum_product, ← sum_mul_sum]

theorem external_commutator_term (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ) (hl : 1 ≤ l)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    seedGevreyWeight ρ (j + l) * ((j + l).choose l : ℝ) * a * b ≤
      ρ⁻¹ * (seedGevreyWeight ρ l * a) * (((j + 1 : ℕ) : ℝ) * seedGevreyWeight ρ (j + 1) * b) := by
  have hden : 0 < seedGevreyWeight ρ l * ((j + 1 : ℕ) : ℝ) * seedGevreyWeight ρ (j + 1) := by
    have h1 := weight_pos hρ l
    have h2 := weight_pos hρ (j + 1)
    positivity
  have h := (div_le_iff₀ hden).mp (external_commutator_ratio_le ρ hρ j l hl)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) hb
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hp

/-- The full truncated external-commutator convolution has a constant independent of the cutoff. -/
theorem external_commutator_sum (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n,
      seedGevreyWeight ρ n * (n.choose (l + 1) : ℝ) * a (l + 1) * b (n - l)) ≤
      ρ⁻¹ * (∑ l ∈ range (N + 1), seedGevreyWeight ρ l * a l) *
        (∑ j ∈ range (N + 1), (j : ℝ) * seedGevreyWeight ρ j * b j) := by
  have hp : ∀ n, 0 ≤ seedGevreyWeight ρ n := fun n => (weight_pos hρ n).le
  calc
    _ ≤ ∑ n ∈ range (N + 1), ∑ l ∈ range n,
        ρ⁻¹ * (seedGevreyWeight ρ (l + 1) * a (l + 1)) *
          (((n - l : ℕ) : ℝ) * seedGevreyWeight ρ (n - l) * b (n - l)) := by
      apply sum_le_sum
      intro n _
      apply sum_le_sum
      intro l hl
      have hln := mem_range.mp hl
      have h := external_commutator_term ρ hρ (n - (l + 1)) (l + 1) (by omega)
        (a (l + 1)) (b (n - l)) (ha _) (hb _)
      have h1 : n - (l + 1) + (l + 1) = n := by omega
      have h2 : n - (l + 1) + 1 = n - l := by omega
      simpa only [h1, h2] using h
    _ = ρ⁻¹ * (∑ n ∈ range (N + 1), ∑ l ∈ range n,
        (seedGevreyWeight ρ (l + 1) * a (l + 1)) *
          (((n - l : ℕ) : ℝ) * seedGevreyWeight ρ (n - l) * b (n - l))) := by
      simp only [mul_assoc, mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
      exact triangular_sum_le_product N (fun l => seedGevreyWeight ρ l * a l)
        (fun j => (j : ℝ) * seedGevreyWeight ρ j * b j)
        (fun l => mul_nonneg (hp l) (ha l))
        (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (hp j)) (hb j))


-- The product with no derivative on its second factor is the companion
-- to the transport estimate. See Euler/UnshiftedProducts.lean and
-- Euler/H6Pressure.lean:228 at the same upstream revision.
theorem unshifted_product_term (ρ : ℝ) (hρ : 0 < ρ)
    (j l : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    seedGevreyWeight ρ (j+l)*((j+l).choose l:ℝ)*a*b ≤
      (seedGevreyWeight ρ l*a)*(seedGevreyWeight ρ j*b) := by
  have he : seedGevreyWeight ρ (j+l)*((j+l).choose l:ℝ)*a*b =
      ((seedGevreyWeight ρ l*a)*(seedGevreyWeight ρ j*b))/((j+l).choose l:ℝ) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left l j)]
    simp only [Nat.add_sub_cancel_right]
    unfold seedGevreyWeight
    rw [pow_add]
    field_simp [factorial_cast_ne_zero]
  have hc : (1:ℝ) ≤ ((j+l).choose l:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left l j)
  rw [he]
  exact div_le_self
    (mul_nonneg (mul_nonneg (weight_pos hρ l).le ha) (mul_nonneg (weight_pos hρ j).le hb)) hc

private theorem triangle_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ m ∈ range (N+1), ∑ j ∈ range (m+1), a j*b (m-j)) ≤
      (∑ j ∈ range (N+1), a j)*(∑ k ∈ range (N+1), b k) := by
  let S := (range (N+1)).sigma fun m => range (m+1)
  let e : (Σ _m : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2,p.1-p.2)
  have hInj : Set.InjOn e S := by
    rintro ⟨m,j⟩ hp ⟨m',j'⟩ hq he
    have h1 : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hp).2)
    have h2 : j' ≤ m' := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hq).2)
    have heq : j = j' ∧ m-j = m'-j' := Prod.mk.inj he
    have hJ := heq.1
    have h : m = m' := by omega
    subst j'
    subst m'
    rfl
  have hSubset : image e S ⊆ range (N+1) ×ˢ range (N+1) := by
    intro p hp
    obtain ⟨⟨m,j⟩,hS,rfl⟩ := mem_image.mp hp
    have hm : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hS).1)
    have hj : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hS).2)
    exact mem_product.mpr ⟨mem_range.mpr (by change j < _; omega),
      mem_range.mpr (by change m-j < _; omega)⟩
  calc
    _ = ∑ p ∈ S, a p.2*b (p.1-p.2) := sum_sigma' _ _ _
    _ = ∑ p ∈ image e S, a p.1*b p.2 :=
      (sum_image (f := fun p => a p.1*b p.2) hInj).symm
    _ ≤ ∑ p ∈ range (N+1) ×ˢ range (N+1), a p.1*b p.2 :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun p _ _ => mul_nonneg (ha p.1) (hb p.2))
    _ = _ := by rw [sum_product,← sum_mul_sum]

theorem unshifted_product_sum (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ m ∈ range (N+1), ∑ j ∈ range (m+1), seedGevreyWeight ρ m*(m.choose j:ℝ)*a j*b (m-j)) ≤
      (∑ j ∈ range (N+1), seedGevreyWeight ρ j*a j)*(∑ k ∈ range (N+1), seedGevreyWeight ρ k*b k) := by
  calc
    _ ≤ ∑ m ∈ range (N+1), ∑ j ∈ range (m+1),
        (seedGevreyWeight ρ j*a j)*(seedGevreyWeight ρ (m-j)*b (m-j)) := by
      apply sum_le_sum
      intro m _
      apply sum_le_sum
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simpa only [Nat.sub_add_cancel hjm] using unshifted_product_term ρ hρ (m-j) j (a j) (b (m-j))
        (ha j) (hb (m-j))
    _ ≤ _ := triangle_le_product N _ _
      (fun j => mul_nonneg (weight_pos hρ j).le (ha j))
      (fun j => mul_nonneg (weight_pos hρ j).le (hb j))

end ChaplyginBlowup.OpenAIWord
