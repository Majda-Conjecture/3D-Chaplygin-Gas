import ChaplyginBlowup.OuterSeedLiftedVelocityScale

/-! Allow the paper's original initial phase covector. Its norm is a
prefrequency cost. The lifted velocity and physical phase are unchanged. -/

noncomputable section

open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7000000 in
theorem preparedPacket_liftedVelocity_lipschitz_from_head_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {freq : ℝ} (hf : 1 ≤ freq) (l : E →L[ℝ] ℝ)
    (b : ℕ → (E × ℝ) → E) {N : ℕ} (hN : 2 ≤ N) (A B : ℝ≥0)
    (hFirst : ∀ q, l (b 1 q) = 0)
    (hHead : ∀ j ∈ Finset.Icc 1 2, LipschitzWith A (b j))
    (hTail : ∀ j ∈ Finset.Icc 3 N, LipschitzWith B (b j)) :
    let L := freq • l
    let U (q : E × ℝ) := ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • b j q
    let K := max 1 ‖l‖
    let rate := 2*freq⁻¹*(A:ℝ)+((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*(B:ℝ)
    LipschitzWith (Real.toNNReal (K*rate)) (fun q => (U q,L (U q))) := by
  intro L U K rate
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  let l₀ := K⁻¹ • l
  have hL₀ : ‖l₀‖ ≤ 1 := by
    change ‖K⁻¹ • l‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hK'.le)]
    have hb : ‖l‖ ≤ K := le_max_right _ _
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hK'.le)).trans_eq (inv_mul_cancel₀ hK'.ne')
  have hFirst₀ (q : E × ℝ) : l₀ (b 1 q) = 0 := by simp only [l₀,smul_apply,hFirst,smul_zero]
  have hUp := Seed.seed_lifted_profileVelocity_lipschitz_from_head_tail hf l₀ hL₀ b hN A B hFirst₀ hHead hTail
  let S : (E × ℝ) →L[ℝ] (E × ℝ) := (fst ℝ E ℝ).prod (K • snd ℝ E ℝ)
  have hS : ‖S‖ ≤ K := by
    apply S.opNorm_le_bound hK'.le
    intro q
    change max ‖q.1‖ ‖K • q.2‖ ≤ K*‖q‖
    rw [norm_smul,Real.norm_of_nonneg hK'.le]
    exact max_le ((norm_fst_le q).trans (le_mul_of_one_le_left (norm_nonneg q) hK))
      (mul_le_mul_of_nonneg_left (norm_snd_le q) hK'.le)
  have hLipS : LipschitzWith (Real.toNNReal K) S := by
    apply S.lipschitz.weaken
    exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hK'.le]; exact hS)
  have hEq : S ∘ (fun q => (U q,(freq • l₀) (U q))) = fun q => (U q,L (U q)) := by
    funext q
    apply Prod.ext
    · rfl
    · change K*(freq*(K⁻¹*l (U q))) = freq*l (U q)
      field_simp [hK'.ne'] <;> ring
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  rw [← hEq]
  have h := hLipS.comp hUp
  have hNorm : Real.toNNReal K * Real.toNNReal rate = Real.toNNReal (K*rate) := by
    apply NNReal.eq
    change ((Real.toNNReal K:ℝ≥0):ℝ)*((Real.toNNReal rate:ℝ≥0):ℝ) = ((Real.toNNReal (K*rate):ℝ≥0):ℝ)
    rw [Real.coe_toNNReal _ hK'.le,Real.coe_toNNReal _ hRate,Real.coe_toNNReal _ (mul_nonneg hK'.le hRate)]
  exact hNorm ▸ h

end ChaplyginBlowup.Acoustic
