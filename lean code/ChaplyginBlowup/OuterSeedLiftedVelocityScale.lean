import ChaplyginBlowup.OuterSeedLiftedProfileBounds

/-! Separate the first two fixed profiles from the higher truncation
orders before estimating the extended seed velocity. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem seed_lifted_profileVelocity_lipschitz_from_head_tail
    {freq : ℝ} (hf : 1 ≤ freq) (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    (b : ℕ → (E × ℝ) → E) {N : ℕ} (hN : 2 ≤ N) (A B : ℝ≥0)
    (hFirst : ∀ q, l (b 1 q) = 0)
    (hHead : ∀ j ∈ Finset.Icc 1 2, LipschitzWith A (b j))
    (hTail : ∀ j ∈ Finset.Icc 3 N, LipschitzWith B (b j)) :
    let L := freq • l
    let U (q : E × ℝ) := ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • b j q
    LipschitzWith
      (Real.toNNReal (2*freq⁻¹*(A:ℝ)+
        ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*(B:ℝ)))
      (fun q => (U q,L (U q))) := by
  classical
  intro L U
  let C (j : ℕ) : ℝ≥0 := if j ≤ 2 then A else B
  let W (j : ℕ) : (E × ℝ) → E := if j ∈ Finset.Icc 1 N then b j else fun _ => 0
  have hW (j : ℕ) : LipschitzWith (C j) (W j) := by
    by_cases hj : j ∈ Finset.Icc 1 N
    · have jr := Finset.mem_Icc.mp hj
      by_cases lo : j ≤ 2
      · simpa only [C,W,if_pos hj,if_pos lo] using hHead j (Finset.mem_Icc.mpr ⟨jr.1,lo⟩)
      · simpa only [C,W,if_pos hj,if_neg lo] using hTail j (Finset.mem_Icc.mpr ⟨by omega,jr.2⟩)
    · simp only [W,if_neg hj]
      exact LipschitzWith.const' 0
  have w1 : W 1 = b 1 := if_pos (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have split1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have split2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have pay :
      freq⁻¹*(C 1:ℝ)+∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^(j-1)*(C j:ℝ) ≤
        2*freq⁻¹*(A:ℝ)+((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*(B:ℝ) := by
    have non : 0 ≤ freq⁻¹ := inv_nonneg.mpr (zero_le_one.trans hf)
    have unit : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
    have tail :
        ∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^(j-1)*(C j:ℝ) ≤
          ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*(B:ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Finset.Icc 3 N, (freq⁻¹)^2*(B:ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have lo := (Finset.mem_Icc.mp hj).1
          rw [show C j = B from if_neg (by omega)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one non unit (by omega)) B.coe_nonneg
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    rw [split2,Finset.sum_insert (by simp : 2 ∉ Finset.Icc 3 N)]
    change freq⁻¹*(A:ℝ)+((freq⁻¹)^1*(A:ℝ)+_) ≤ _
    simp only [pow_one]
    linarith only [tail]
  have hLip := seed_lifted_profileVelocity_lipschitz hf l hl W N C
    (fun q => by rw [w1]; exact hFirst q) hW
  have read (q : E × ℝ) :
      freq⁻¹ • W 1 q+∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • W j q = U q := by
    dsimp only [U]
    rw [split1,Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 N),w1,pow_one]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [show W j = b j from if_pos (Finset.mem_Icc.mpr
        ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩)]
  have hEq : (fun q => freq⁻¹ • W 1 q+∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • W j q) = U := funext read
  rw [← hEq]
  exact hLip.weaken (Real.toNNReal_mono pay)

end ChaplyginBlowup.Seed
