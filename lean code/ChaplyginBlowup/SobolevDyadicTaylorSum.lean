import ChaplyginBlowup.SobolevFromFourierBands
import ChaplyginBlowup.DyadicSobolevTransfer

/-! The Sobolev estimate for finite Taylor sums with dyadically scaled
zeroth- and integer-order bounds. The input and output use Plancherel's
actual weighted representatives. -/

noncomputable section

open MeasureTheory Finset
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem fourierBand_finset_sum (k : ℕ) (J : Finset ℕ) (term : ℕ → SpatialL2) :
    fourierBand k (∑ j ∈ J, term j) = ∑ j ∈ J, fourierBand k (term j) := by
  have hZero : fourierBand k 0 = 0 := norm_le_zero_iff.mp (by simpa using norm_fourierBand_le k 0)
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hZero
  | insert j J hJ ih => rw [Finset.sum_insert hJ,Finset.sum_insert hJ,fourierBand_add,ih]

private theorem norm_fourierBand_le_min_of_dyadic_bounds
    {m : ℕ} {k j : ℕ} {u g : SpatialL2} {B : ℝ} (hB : 0 ≤ B)
    (hg : IsWeightedTransform m u g) (hLow : ‖u‖ ≤ B) (hHigh : ‖g‖ ≤ (2:ℝ)^((m:ℝ)*(j:ℝ))*B) :
    ‖fourierBand k u‖ ≤ min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)))*B := by
  have low := (norm_fourierBand_le k u).trans hLow
  have high : ‖fourierBand k u‖ ≤ (2:ℝ)^(-(m:ℝ)*((k:ℝ)-j))*B := calc
    _ ≤ (2:ℝ)^(-(m:ℝ)*(k:ℝ))*‖g‖ :=
      norm_fourierBand_le_of_weightedTransform (Nat.cast_nonneg m) k hg
    _ ≤ (2:ℝ)^(-(m:ℝ)*(k:ℝ))*((2:ℝ)^((m:ℝ)*(j:ℝ))*B) :=
      mul_le_mul_of_nonneg_left hHigh (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_add (by norm_num)]
      congr 2
      ring
  rw [min_mul_of_nonneg _ _ hB,one_mul]
  exact le_min low high

/-- Given the real spatial summands of a dyadic expansion, the loss at high
output frequencies is paid by the higher integer norm of each summand. -/
theorem exists_weightedTransform_finset_sum_of_dyadic_bounds
    (J : Finset ℕ) {s : ℝ} (m : ℕ) (hs : 0 < s) (hsm : s < (m:ℝ))
    {B : ℝ} (hB : 0 ≤ B) (term high : ℕ → SpatialL2) (size : ℕ → ℝ)
    (hSize : ∀ j ∈ J, 0 ≤ size j)
    (hHigh : ∀ j ∈ J, IsWeightedTransform m (term j) (high j))
    (zeroth : ∀ j ∈ J, ‖term j‖ ≤ size j)
    (integer : ∀ j ∈ J, ‖high j‖ ≤ (2:ℝ)^((m:ℝ)*(j:ℝ))*size j)
    (energy : (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*size j)^2) ≤ B^2) :
    let C := (1-(2:ℝ)^(s-m))⁻¹+(1-(2:ℝ)^(-s))⁻¹
    let u := ∑ j ∈ J, term j
    ∃ g : SpatialL2, IsWeightedTransform s u g ∧ ‖g‖ ≤ ((2:ℝ)^s*C)*B := by
  intro C u
  have rateUp : (2:ℝ)^(s-m) ≤ 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonpos.mpr hsm.le)
  have rateDown : (2:ℝ)^(-s) ≤ 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr hs.le)
  have hC : 0 ≤ C :=
    add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr rateUp)) (inv_nonneg.mpr (sub_nonneg.mpr rateDown))
  let output (k : ℕ) := (2:ℝ)^(s*(k:ℝ))*‖fourierBand k u‖
  let input (j : ℕ) := (2:ℝ)^(s*(j:ℝ))*size j
  let transfer (k j : ℕ) := (2:ℝ)^(s*((k:ℝ)-j))*min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)))
  have oneBand (k : ℕ) : output k ≤ ∑ j ∈ J, transfer k j*input j := by
    have bound : ‖fourierBand k u‖ ≤ ∑ j ∈ J,
        min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)))*size j := by
      rw [show fourierBand k u = ∑ j ∈ J, fourierBand k (term j) from fourierBand_finset_sum k J term]
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun j hj => norm_fourierBand_le_min_of_dyadic_bounds (hSize j hj)
        (hHigh j hj) (zeroth j hj) (integer j hj)
    calc
      _ ≤ (2:ℝ)^(s*(k:ℝ))*(∑ j ∈ J, min 1 ((2:ℝ)^(-(m:ℝ)*((k:ℝ)-j)))*size j) :=
        mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have hScale : (2:ℝ)^(s*(k:ℝ)) = (2:ℝ)^(s*((k:ℝ)-j))*(2:ℝ)^(s*(j:ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
        rw [hScale]
        dsimp only [transfer,input]
        ring
  have bounds (K : Finset ℕ) : (∑ k ∈ K, (output k)^2) ≤ (C*B)^2 := calc
    _ ≤ C^2*(∑ j ∈ J, (input j)^2) := sum_sq_le_of_dyadic_sobolev_bands J K m hs hsm
      (fun _ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
      (fun k _ => oneBand k)
    _ ≤ C^2*B^2 := mul_le_mul_of_nonneg_left energy (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm
  obtain ⟨G,hG,hNorm⟩ := exists_weightedTransform_of_fourierBand_sum hs.le (mul_nonneg hC hB) u bounds
  exact ⟨G,hG,hNorm.trans_eq (mul_assoc _ _ _).symm⟩

end ChaplyginBlowup.Sobolev
