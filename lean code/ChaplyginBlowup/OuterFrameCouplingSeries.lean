import ChaplyginBlowup.OuterScaleWidths

/-! Accumulate the frame-coupling errors at the manuscript's actual
scales, including the two initial occurrences of the same scale. -/

noncomputable section

open Finset

namespace ChaplyginBlowup

theorem outerFrameScale_inv_pow_four_sum_le {z : ℝ} (hz : 2 ≤ z) (j : ℕ) :
    (∑ i ∈ range j, (outerFrameScale z i ^ 4)⁻¹) ≤ 3*(outerFrameScale z 0 ^ 4)⁻¹ := by
  let b (i : ℕ) := ((outerFastScale z i ^ 4)^4)⁻¹
  have hScale (i : ℕ) : 2 ≤ outerFastScale z i := by
    induction i with
    | zero => exact hz
    | succ i hi =>
      exact (by norm_num : (2:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hi _)
  have h₀ (i : ℕ) : 0 ≤ b i := by
    dsimp only [b]
    positivity
  have hHalf (i : ℕ) : b i ≤ 1/2 := by
    have hp := (by norm_num : (2:ℝ) ≤ (2^4)^4).trans
      (pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ zero_le_two (hScale i) 4) 4)
    exact (inv_anti₀ zero_lt_two hp).trans_eq (by norm_num)
  have hStep (i : ℕ) : b (i+1) ≤ b i/2 := by
    have hEq : b (i+1) = b i^2 := by
      dsimp only [b,outerFastScale]
      rw [inv_pow]
      congr 1
      ring
    rw [hEq,pow_two]
    have h := mul_le_mul_of_nonneg_left (hHalf i) (h₀ i)
    linarith only [h]
  have hPartial (i : ℕ) : (∑ k ∈ range i, b k)+2*b i ≤ 2*b 0 := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [sum_range_succ]
      linarith only [hi,hStep i]
  cases j with
  | zero =>
    rw [sum_range_zero]
    positivity
  | succ j =>
    rw [sum_range_succ']
    change (∑ i ∈ range j, b i)+b 0 ≤ 3*b 0
    linarith only [hPartial j,h₀ j]

private theorem abs_log_le_twice_error {x : ℝ} (hx : 0 < x) (hHalf : 1/2 ≤ x) :
    |Real.log x| ≤ 2*|x-1| := by
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv,show x⁻¹-1 = (1-x)/x by field_simp [hx.ne']] at h
    have hInv : (1-x)/x ≤ 2*|x-1| := by
      apply (div_le_iff₀ hx).2
      have hb := mul_le_mul_of_nonneg_left hHalf (abs_nonneg (x-1))
      linarith only [hb,neg_abs_le (x-1)]
    linarith only [h.trans hInv]
  · have h := Real.log_le_sub_one_of_pos hx
    linarith only [h,le_abs_self (x-1),abs_nonneg (x-1)]

/-- One initial coupling and the relative errors on the constructed
prefix give a uniform positive coupling through the last available layer. -/
theorem outer_frameCoupling_bounds {z : ℝ} (hz : 2 ≤ z)
    (hx : 12000 ≤ outerFrameScale z 0) (a : ℕ → ℝ) (ha : a 0 = 1)
    {n : ℕ} (hStep : ∀ j < n, |a (j+1)/a j-1| ≤ 22*(outerFrameScale z j ^ 4)⁻¹) :
    ∀ j ≤ n, 1/2 ≤ a j ∧ a j ≤ 2 ∧ |Real.log (a j)| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ := by
  let b (j : ℕ) := (outerFrameScale z j ^ 4)⁻¹
  have hB (j : ℕ) : 0 ≤ b j := by dsimp only [b]; positivity
  have hTotal (j : ℕ) : (∑ i ∈ range j, b i) ≤ 3*b 0 :=
    outerFrameScale_inv_pow_four_sum_le hz j
  have hInitBound : 132*b 0 ≤ 1/2 := by
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 12000^4)
      (pow_le_pow_left₀ (by norm_num) hx 4)
    dsimp only [b]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 132)).trans (by norm_num)
  have hRatio (j : ℕ) (hj : j < n) : 1/2 ≤ a (j+1)/a j := by
    have hb := (single_le_sum (f := b) (fun i _ => hB i)
      (mem_range.mpr (Nat.lt_succ_self j))).trans (hTotal (j+1))
    have hAbs := (abs_le.mp (hStep j hj)).1
    change -(22*b j) ≤ a (j+1)/a j-1 at hAbs
    linarith only [hb,hInitBound,hAbs,hB 0]
  have hPos (j : ℕ) : j ≤ n → 0 < a j := by
    induction j with
    | zero =>
      intro _
      simpa only [ha] using zero_lt_one
    | succ j ih =>
      intro hj
      have h := (lt_div_iff₀ (ih (Nat.le_of_lt hj))).mp
        ((by norm_num : (0:ℝ) < 1/2).trans_le (hRatio j hj))
      simpa only [zero_mul] using h
  have hLog (j : ℕ) : j ≤ n → |Real.log (a j)| ≤ 44*(∑ i ∈ range j, b i) := by
    induction j with
    | zero => simp [ha]
    | succ j ih =>
      intro hj
      have hNew := hPos (j+1) hj
      have hOld := hPos j (Nat.le_of_lt hj)
      have hSmall := (abs_log_le_twice_error (div_pos hNew hOld) (hRatio j hj)).trans
        (mul_le_mul_of_nonneg_left (hStep j hj) (by norm_num))
      rw [Real.log_div hNew.ne' hOld.ne'] at hSmall
      change |Real.log (a (j+1))-Real.log (a j)| ≤ 2*(22*b j) at hSmall
      rw [sum_range_succ]
      have hSum := abs_add_le (Real.log (a (j+1))-Real.log (a j)) (Real.log (a j))
      rw [sub_add_cancel] at hSum
      linarith only [ih (Nat.le_of_lt hj),hSmall,hSum]
  have hLogTwo : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ) < 2))
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  intro j hj
  have hBound : |Real.log (a j)| ≤ 132*b 0 := by
    have h := mul_le_mul_of_nonneg_left (hTotal j) (by norm_num : (0:ℝ) ≤ 44)
    linarith only [hLog j hj,h]
  have hSmall := abs_le.mp ((hBound.trans hInitBound).trans hLogTwo)
  refine ⟨(Real.log_le_log_iff (by norm_num) (hPos j hj)).mp ?_,
    (Real.log_le_log_iff (hPos j hj) (by norm_num)).mp hSmall.2,hBound⟩
  rw [one_div,Real.log_inv]
  exact hSmall.1

end ChaplyginBlowup
