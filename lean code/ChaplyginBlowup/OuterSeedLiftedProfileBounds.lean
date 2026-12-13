import ChaplyginBlowup.OuterSeedPhaseGraphFlow

/-! In the co-moving seed labels the first profile is transverse. Its
velocity can therefore enter the extended system without a factor of the
frequency in the angular equation. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem seed_lifted_profileVelocity_lipschitz
    {freq : ℝ} (hf : 1 ≤ freq) (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    (b : ℕ → (E × ℝ) → E) (N : ℕ) (C : ℕ → ℝ≥0)
    (hFirst : ∀ q, l (b 1 q) = 0)
    (hL : ∀ j, LipschitzWith (C j) (b j)) :
    let L := freq • l
    let B (q : E × ℝ) := freq⁻¹ • b 1 q + ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • b j q
    LipschitzWith
      (Real.toNNReal (freq⁻¹*(C 1:ℝ)+
        ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^(j-1)*(C j:ℝ)))
      (fun q => (B q,L (B q))) := by
  intro L B
  let J : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod L
  have hf' : 0 < freq := zero_lt_one.trans_le hf
  have hS : 0 ≤ freq⁻¹*(C 1:ℝ)+∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^(j-1)*(C j:ℝ) := by positivity
  have capacity (v : E) : ‖J v‖ ≤ freq * ‖v‖ := by
    change max ‖v‖ ‖L v‖ ≤ _
    refine max_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg v)) ?_
    change ‖freq • l v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hf']
    exact mul_le_mul_of_nonneg_left ((l.le_opNorm v).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (norm_nonneg v))) hf'.le
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ hS, dist_eq_norm, dist_eq_norm]
  change ‖J (B x)-J (B y)‖ ≤ _
  let d (j : ℕ) := b j x-b j y
  have diff (j : ℕ) : ‖d j‖ ≤ (C j:ℝ)*‖x-y‖ := by
    simpa only [dist_eq_norm] using (hL j).dist_le_mul x y
  have head : ‖J (d 1)‖ = ‖d 1‖ := by
    change max ‖d 1‖ ‖freq • l (d 1)‖ = _
    dsimp only [d]
    rw [map_sub,hFirst,hFirst,sub_self,smul_zero,norm_zero,max_eq_left (norm_nonneg _)]
  have exponents (j : ℕ) (hj : j ∈ Finset.Icc 2 N) :
      (freq⁻¹)^j*freq = (freq⁻¹)^(j-1) := by
    have jp : 1 ≤ j := (by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1
    conv_lhs => rw [← Nat.sub_add_cancel jp]
    rw [pow_succ,mul_assoc,inv_mul_cancel₀ hf'.ne',mul_one]
  rw [← map_sub]
  have read : B x-B y = freq⁻¹ • d 1+∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • d j := by
    dsimp only [B,d]
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  rw [read,map_add,map_smul,map_sum]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
  rw [add_mul,Finset.sum_mul]
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hf'.le),head,mul_assoc]
    exact mul_le_mul_of_nonneg_left (diff 1) (inv_nonneg.mpr hf'.le)
  · apply Finset.sum_le_sum
    intro j hj
    have hp : 0 ≤ (freq⁻¹)^j := by positivity
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    calc
      _ ≤ (freq⁻¹)^j*(freq*((C j:ℝ)*‖x-y‖)) :=
        mul_le_mul_of_nonneg_left ((capacity _).trans (mul_le_mul_of_nonneg_left (diff j) hf'.le)) hp
      _ = ((freq⁻¹)^j*freq)*((C j:ℝ)*‖x-y‖) := by ring
      _ = _ := by rw [exponents j hj,mul_assoc]

end ChaplyginBlowup.Seed
