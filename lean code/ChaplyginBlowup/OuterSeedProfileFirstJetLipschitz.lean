import ChaplyginBlowup.OuterSeedPulledVelocityBounds

/-! The physical space–angle Lipschitz bounds at a fixed time follow from
the closed cylindrical first jet, also at the two endpoints. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed
open Acoustic

theorem seed_profileVelocity_lipschitz_of_closed_firstJet {T : ℝ} (V : SoundProfile)
    {t : ℝ} (ht : t ∈ Icc 0 T) {M : ℝ≥0} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    DifferentiableOn ℝ V Ω →
    (∀ e ∈ Ω, ‖fderivWithin ℝ V Ω e‖ ≤ M) →
    LipschitzWith M (fun p : Space × ℝ => (V ((t,p.1),p.2)).fst) := by
  intro S Ω diff cap
  let F (p : Space × ℝ) : SpaceTime × ℝ := ((t,p.1),p.2)
  let J : (Space × ℝ) →L[ℝ] (SpaceTime × ℝ) :=
    ((0 : (Space × ℝ) →L[ℝ] ℝ).prod (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)
  have hJ : ‖J‖ ≤ 1 := by
    apply J.opNorm_le_bound zero_le_one
    intro p
    change max (max ‖(0:ℝ)‖ ‖p.1‖) ‖p.2‖ ≤ 1*max ‖p.1‖ ‖p.2‖
    rw [norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have inside (p : Space × ℝ) : F p ∈ Ω := ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
  have d (p : Space × ℝ) : HasFDerivAt (fun q => (V (F q)).fst)
      ((fst ℝ Space ℝ).comp ((fderivWithin ℝ V Ω (F p)).comp J)) p := by
    have hF : HasFDerivAt F J p :=
      (((hasFDerivAt_const t p).prodMk (fst ℝ Space ℝ).hasFDerivAt).prodMk (snd ℝ Space ℝ).hasFDerivAt)
    exact ((diff _ (inside p)).hasFDerivWithinAt.comp_hasFDerivAt p hF
      (Filter.Eventually.of_forall inside)).fst
  apply lipschitzWith_of_nnnorm_fderiv_le (fun p => (d p).differentiableAt)
  intro p
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,(d p).fderiv]
  calc
    _ ≤ ‖fst ℝ Space ℝ‖*‖(fderivWithin ℝ V Ω (F p)).comp J‖ := opNorm_comp_le _ _
    _ ≤ ‖(fderivWithin ℝ V Ω (F p)).comp J‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_fst_le ℝ Space ℝ)
    _ ≤ ‖fderivWithin ℝ V Ω (F p)‖*‖J‖ := opNorm_comp_le _ _
    _ ≤ ‖fderivWithin ℝ V Ω (F p)‖ := mul_le_of_le_one_right (norm_nonneg _) hJ
    _ ≤ (M:ℝ) := cap (F p) (inside p)

end ChaplyginBlowup.Seed
