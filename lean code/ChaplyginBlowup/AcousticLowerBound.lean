import ChaplyginBlowup.AcousticLowerCoefficient

/-! Bounds on the precise zeroth-order operator of the canonical acoustic system. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem norm_energyPairMap_le (p : ℝ) (q : Space) :
    ‖energyPairMap (p,q)‖ ≤ ‖p‖ + ‖q‖ := by
  have h : energyPairMap (p,q) = energyPairMap (p,0) + energyPairMap (0,q) := by
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [h]
  have h₁ : ‖energyPairMap (p,0)‖ = ‖p‖ := WithLp.norm_toLp_fst 2 ℝ Space p
  have h₂ : ‖energyPairMap (0,q)‖ = ‖q‖ := WithLp.norm_toLp_snd 2 ℝ Space q
  exact (norm_add_le _ _).trans_eq (congrArg₂ (· + ·) h₁ h₂)

set_option maxHeartbeats 1250000 in
theorem acousticLower_norm_le (d : ℝ) (k : Space) (A : Space →L[ℝ] Space) :
    ‖acousticLower d k A‖ ≤ |d| + 2*‖k‖ + ‖A‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro U
  have hs : ‖U.fst‖ ≤ ‖U‖ := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) U
  have hq : ‖U.snd‖ ≤ ‖U‖ := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) U
  have hAdj : ‖A.adjoint‖ = ‖A‖ := (adjoint (𝕜 := ℝ)).norm_map A
  have h₁ : ‖d * U.fst - ⟪k,U.snd⟫‖ ≤ (|d| + ‖k‖) * ‖U‖ := by
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_eq_abs d]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  have h₂ : ‖U.fst • k - A.adjoint U.snd‖ ≤ (‖k‖ + ‖A‖) * ‖U‖ := by
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,mul_comm ‖U.fst‖]
      exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    · rw [← hAdj]
      exact (A.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  rw [acousticLower_apply]
  exact (norm_energyPairMap_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem acousticLower_sub (d d' : ℝ) (k k' : Space) (A A' : Space →L[ℝ] Space) :
    acousticLower d k A - acousticLower d' k' A' = acousticLower (d-d') (k-k') (A-A') := by
  ext1 U
  simp only [sub_apply,acousticLower_apply]
  rw [← energyPairMap.map_sub,Prod.mk_sub_mk,adjoint.map_sub]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [inner_sub_left,sub_mul]
    ring
  · simp only [smul_sub,sub_apply]
    abel

end ChaplyginBlowup.Acoustic
