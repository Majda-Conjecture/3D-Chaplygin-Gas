import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The (L^2) dyadic summation used in the Sobolev composition estimate.
The two geometric rates correspond to observation below and above the
frequency of one term in the telescoping expansion. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Sobolev

private theorem sum_geometric_between_scales (J : Finset ℕ) (k : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b) (hb₁ : b < 1) :
    (∑ j ∈ J, a^(k-j)*b^(j-k)) ≤ (1-a)⁻¹+(1-b)⁻¹ := by
  let left := J.filter (fun j => j ≤ k)
  let right := J.filter (fun j => ¬ j ≤ k)
  have hLeft : (∑ j ∈ left, a^(k-j)*b^(j-k)) =
      ∑ d ∈ left.image (fun j => k-j), a^d := by
    calc
      _ = ∑ j ∈ left, a^(k-j) := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.sub_eq_zero_of_le (mem_filter.mp hj).2, pow_zero,mul_one]
      _ = _ := by
        symm
        apply sum_image
        intro i hi j hj h
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        change k-i = k-j at h
        omega
  have hRight : (∑ j ∈ right, a^(k-j)*b^(j-k)) =
      ∑ d ∈ right.image (fun j => j-k), b^d := by
    calc
      _ = ∑ j ∈ right, b^(j-k) := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hj).2)),pow_zero,one_mul]
      _ = _ := by
        symm
        apply sum_image
        intro i hi j hj h
        have hi' := Nat.lt_of_not_ge (mem_filter.mp hi).2
        have hj' := Nat.lt_of_not_ge (mem_filter.mp hj).2
        change i-k = j-k at h
        omega
  have hA := (summable_geometric_of_lt_one ha ha₁).sum_le_tsum (left.image (fun j => k-j))
    (fun i _ => pow_nonneg ha i)
  have hB := (summable_geometric_of_lt_one hb hb₁).sum_le_tsum (right.image (fun j => j-k))
    (fun i _ => pow_nonneg hb i)
  rw [tsum_geometric_of_lt_one ha ha₁] at hA
  rw [tsum_geometric_of_lt_one hb hb₁] at hB
  rw [← sum_filter_add_sum_filter_not J (fun j => j ≤ k) (fun j => a^(k-j)*b^(j-k))]
  exact add_le_add (hLeft.trans_le hA) (hRight.trans_le hB)

/-- A square-summable dyadic input controls the finite weighted output
whenever each output frequency has this two-sided geometric bound. -/
theorem sum_sq_le_of_dyadic_transfer (J K : Finset ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b) (hb₁ : b < 1)
    {input output : ℕ → ℝ} (hOutput : ∀ k ∈ K, 0 ≤ output k)
    (hBound : ∀ k ∈ K, output k ≤ ∑ j ∈ J, (a^(k-j)*b^(j-k))*input j) :
    (∑ k ∈ K, (output k)^2) ≤ ((1-a)⁻¹+(1-b)⁻¹)^2*(∑ j ∈ J, (input j)^2) := by
  let w (k j : ℕ) := a^(k-j)*b^(j-k)
  let C := (1-a)⁻¹+(1-b)⁻¹
  have hC : 0 ≤ C :=
    add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ha₁.le)) (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le))
  have hW (k j : ℕ) : 0 ≤ w k j := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)
  have hRow (k : ℕ) : ∑ j ∈ J, w k j ≤ C := sum_geometric_between_scales J k ha ha₁ hb hb₁
  have hCol (j : ℕ) : ∑ k ∈ K, w k j ≤ C := by
    have swapped (k : ℕ) : b^(j-k)*a^(k-j) = w k j := mul_comm _ _
    simpa only [swapped,C,add_comm ((1-b)⁻¹)] using
      (sum_geometric_between_scales K j hb hb₁ ha ha₁)
  have step (k : ℕ) (hk : k ∈ K) : (output k)^2 ≤ C*∑ j ∈ J, w k j*(input j)^2 := by
    have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul J
      (r := fun j => w k j*input j)
      (f := w k) (g := fun j => w k j*(input j)^2)
      (fun j _ => hW k j) (fun j _ => mul_nonneg (hW k j) (sq_nonneg _))
      (fun j _ => (show (w k j*input j)^2 = w k j*(w k j*(input j)^2) by ring).le)
    exact ((pow_le_pow_left₀ (hOutput k hk) (hBound k hk) 2).trans hCS).trans
      (mul_le_mul_of_nonneg_right (hRow k) (sum_nonneg fun j _ => mul_nonneg (hW k j) (sq_nonneg _)))
  calc
    _ ≤ ∑ k ∈ K, C*(∑ j ∈ J, w k j*(input j)^2) :=
      sum_le_sum fun k hk => step k hk
    _ = C*(∑ j ∈ J, (∑ k ∈ K, w k j)*(input j)^2) := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ C*(∑ j ∈ J, C*(input j)^2) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)) hC
    _ = _ := by rw [← mul_sum, pow_two,mul_assoc]

/-- Sum output dyadic Sobolev norms after controlling each pair of
bands by a zeroth-order bound and an (m)-derivative bound. -/
theorem sum_sq_le_of_dyadic_sobolev_bands (J K : Finset ℕ) {s : ℝ} (m : ℕ)
    (hs : 0 < s) (hsm : s < (m:ℝ)) {input output : ℕ → ℝ}
    (hOutput : ∀ k ∈ K, 0 ≤ output k)
    (hBound : ∀ k ∈ K, output k ≤ ∑ j ∈ J,
      ((2:ℝ)^(s*((k:ℝ)-j))*min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j))))*input j) :
    (∑ k ∈ K, (output k)^2) ≤
      ((1-(2:ℝ)^(s-m))⁻¹+(1-(2:ℝ)^(-s))⁻¹)^2*(∑ j ∈ J, (input j)^2) := by
  let a := (2:ℝ)^(s-m)
  let b := (2:ℝ)^(-s)
  have hBase : (1:ℝ) < 2 := by norm_num
  have hBase₀ : 0 ≤ (2:ℝ) := by norm_num
  have ha : a < 1 := (Real.rpow_lt_rpow_of_exponent_lt hBase (sub_neg.mpr hsm)).trans_eq (Real.rpow_zero _)
  have hb : b < 1 := (Real.rpow_lt_rpow_of_exponent_lt hBase (neg_lt_zero.mpr hs)).trans_eq (Real.rpow_zero _)
  have eq (k j : ℕ) :
      (2:ℝ)^(s*((k:ℝ)-j))*min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j))) =
        a^(k-j)*b^(j-k) := by
    by_cases h : j ≤ k
    · have hkj : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast h)
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
      have cap : (2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hBase.le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hkj)).trans_eq
          (Real.rpow_zero _)
      rw [min_eq_right cap,← Real.rpow_add (by norm_num),Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
      dsimp only [a]
      rw [← Real.rpow_mul_natCast hBase₀,Nat.cast_sub h]
      congr 1
      ring
    · have h' : k ≤ j := (Nat.lt_of_not_ge h).le
      have hkj : (k:ℝ)-j ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h')
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
      have cap : 1 ≤ (2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)) := by
        rw [← Real.rpow_zero (2:ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hBase.le
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hm) hkj)
      rw [min_eq_left cap,mul_one,Nat.sub_eq_zero_of_le h',pow_zero,one_mul]
      dsimp only [b]
      rw [← Real.rpow_mul_natCast hBase₀,Nat.cast_sub h']
      congr 1
      ring
  refine sum_sq_le_of_dyadic_transfer J K (Real.rpow_nonneg hBase₀ _) ha (Real.rpow_nonneg hBase₀ _) hb
    hOutput (fun k hk => ?_)
  simpa only [eq] using hBound k hk

end ChaplyginBlowup.Sobolev
