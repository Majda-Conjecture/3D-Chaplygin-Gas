import ChaplyginBlowup.NewtonIterationOnRadii

/-! The two radius losses and the smallness threshold in Lemma 2.4. -/

noncomputable section

open scoped BigOperators
namespace ChaplyginBlowup.Newton

/-- The radius before the Newton step, after the preceding pairs of losses. -/
def iterationRadius (a : ℝ) (n : ℕ) : ℝ :=
  a + 2 * ∑ i ∈ Finset.range n, radiusLoss i

theorem iterationRadius_zero (a : ℝ) : iterationRadius a 0 = a := by
  simp [iterationRadius]

theorem iterationRadius_succ (a : ℝ) (n : ℕ) :
    iterationRadius a (n+1) = iterationRadius a n+2*radiusLoss n := by
  simp only [iterationRadius,Finset.sum_range_succ,mul_add,add_assoc]

/-- Both intermediate and completed Newton steps fit in the same limiting radius. -/
theorem iterationRadius_bounds (a : ℝ) (n : ℕ) :
    a ≤ iterationRadius a n ∧
    iterationRadius a n < iterationRadius a n+radiusLoss n ∧
    iterationRadius a n+radiusLoss n < iterationRadius a (n+1) ∧
    iterationRadius a (n+1) ≤ a+1/2 := by
  have hδ := radiusLoss_pos n
  have hSumNonneg : 0 ≤ ∑ i ∈ Finset.range n, radiusLoss i :=
    Finset.sum_nonneg fun i _ => (radiusLoss_pos i).le
  have hSum := radiusLoss_sum.1.sum_le_tsum (Finset.range (n+1)) (fun i _ => (radiusLoss_pos i).le)
  rw [radiusLoss_sum.2] at hSum
  refine ⟨le_add_of_nonneg_right (mul_nonneg zero_le_two hSumNonneg),
    lt_add_of_pos_right _ hδ, ?_, ?_⟩
  · rw [iterationRadius_succ]
    linarith only [hδ]
  · unfold iterationRadius
    linarith only [hSum]

set_option maxHeartbeats 3000000 in
/-- The manuscript's choice of the Newton threshold. It controls the
double-exponential comparison, the actual neighborhood at every iterate,
and the final correction size. -/
theorem exists_iterationRadius_threshold {C B γ : ℝ} (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hγ : 0 ≤ γ) :
    ∃ CNewton : ℝ, 0 < CNewton ∧ ∀ {G K : ℝ}, 1 ≤ G → CNewton*G ≤ K →
      let A := K-CNewton*G/2
      let B' := CNewton*G/4
      0 ≤ A ∧ 0 ≤ B' ∧ Real.exp (-A) ≤ 1/2 ∧
      2*Real.exp (-A) < Real.exp (-γ*G) ∧
      Real.exp (-K+B*G) ≤ Real.exp (-A-B') ∧
      (∀ n : ℕ, 3*(C*G*((radiusLoss n)⁻¹)^15) ≤ (2-Real.sqrt 2)*B'*Real.sqrt 2^n) ∧
      2*Real.exp (-A) ≤ Real.exp (-K+CNewton*G) := by
  obtain ⟨d,hd,hCost⟩ := radiusLoss_cost
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hgap := sub_pos.mpr hsqrt
  let CNewton := max (4*B) (max (4*γ+8) (12*C*d/(2-Real.sqrt 2)))
  have hNB : 4*B ≤ CNewton := le_max_left ..
  have hNγ : 4*γ+8 ≤ CNewton := (le_max_left _ _).trans (le_max_right _ _)
  have hNC : 12*C*d/(2-Real.sqrt 2) ≤ CNewton :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hN : 0 < CNewton := by linarith only [hγ,hNγ]
  refine ⟨CNewton,hN,?_⟩
  intro G K hG hKG A B'
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hNG : 0 ≤ CNewton*G := mul_nonneg hN.le hG₀
  have hNγG := mul_le_mul_of_nonneg_right hNγ hG₀
  have hNBG := mul_le_mul_of_nonneg_right hNB hG₀
  have hγG := mul_nonneg hγ hG₀
  have hA : CNewton*G/2 ≤ A := by dsimp only [A]; linarith only [hKG]
  have hA₀ : 0 ≤ A := (div_nonneg hNG zero_le_two).trans hA
  have hB' : 0 ≤ B' := div_nonneg hNG (by norm_num)
  have hTwo : 2*Real.exp (-A) ≤ Real.exp (1-A) := by
    have he := Real.add_one_le_exp (1:ℝ)
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_nonneg _)
  have hBall : 2*Real.exp (-A) < Real.exp (-γ*G) := by
    refine hTwo.trans_lt (Real.exp_lt_exp.mpr ?_)
    rw [neg_mul]
    nlinarith only [hA,hNγG,hG,hγG]
  have hEγ : Real.exp (-γ*G) ≤ 1 := Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using neg_nonpos.mpr hγG)
  have hSmall : Real.exp (-A) ≤ 1/2 := by
    linarith only [hBall.le.trans hEγ]
  have hInitial : Real.exp (-K+B*G) ≤ Real.exp (-A-B') := by
    apply Real.exp_le_exp.mpr
    dsimp only [A,B']
    nlinarith only [hNBG]
  refine ⟨hA₀,hB',hSmall,hBall,hInitial,?_,?_⟩
  · intro n
    have hNum := (div_le_iff₀ hgap).mp hNC
    have hScaled := mul_le_mul_of_nonneg_right hNum
      (mul_nonneg hG₀ (pow_nonneg (Real.sqrt_nonneg 2) n))
    rw [hCost]
    dsimp only [B']
    nlinarith only [hScaled]
  · refine hTwo.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [A]
    nlinarith only [hNγG,hG,hγG]

end ChaplyginBlowup.Newton
