import ChaplyginBlowup.ManuscriptNewtonTrialFlowFromSobolevPaths

/-! Apply the relative particle construction to the weighted value
and first derivative of the actual velocity correction. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10000000 in
theorem exists_initializedNewtonTrialParticleFlow_of_weighted_caps
    {T K B δ a R : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hSmall : T*(K^2*(B+1)*δ) ≤ 1)
    (Φ₀ : ℝ → Space ≃ₜ Space) (v₀ v : SpaceTime → Space)
    (P₀ : ClosedBackgroundSobolevPath hT v₀ 0) (P : ClosedBackgroundSobolevPath hT v 0)
    (hv₀ : ContDiff ℝ 2 v₀) (hv : ContDiff ℝ 2 v) :
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ClosedSlabFlowRegularity T X v₀ → (∀ x, X (0,x) = x) →
    (∀ t : I, ContDiff ℝ ∞ (Φ₀ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ₀ t).symm : Space → Space)) →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ₀ t : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ₀ t).symm : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x)) →
    (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => X (t,y)) x‖ ≤ B) →
    (∀ (t : I) x, let χ := conjugatingWeight a R x
      χ*‖(v-v₀) (t,x)‖ ≤ δ ∧ χ*‖fderiv ℝ (v-v₀) (t,x)‖ ≤ δ) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Z (z : SpaceTime) := Φ z.1 z.2
      (∀ x, Z (0,x) = x) ∧
      (∀ (t : I) x, HasDerivWithinAt (fun s => Z (s,x)) (v (t,Z (t,x))) I (t:ℝ)) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
      ∀ t : I,
        eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) ∧
        eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) := by
  intro X I S hFlow hStart hX hY hXF hYF hJets hDisp hX₂ hWeighted
  have hUnweighted (t : I) (x : Space) : ‖v (t,x)-v₀ (t,x)‖ ≤ δ ∧
      ‖velocityJacobian v (t,x)-velocityJacobian v₀ (t,x)‖ ≤ δ := by
    have hχ : 1 ≤ conjugatingWeight a R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    obtain ⟨hW,hD⟩ := hWeighted t x
    refine ⟨(le_mul_of_one_le_left (norm_nonneg _) hχ).trans hW,?_⟩
    let z : SpaceTime := (t,x)
    have hV := hv.differentiable (by norm_num) z
    have hV₀ := hv₀.differentiable (by norm_num) z
    have hd : ‖fderiv ℝ (v-v₀) z‖ ≤ δ :=
      (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ (v-v₀) z)) hχ).trans hD
    apply opNorm_le_bound _ hδ
    intro p
    rw [sub_apply,velocityJacobian_apply hV,velocityJacobian_apply hV₀]
    unfold directional
    rw [← sub_apply,← fderiv_sub hV hV₀]
    exact ((fderiv ℝ (v-v₀) z).le_opNorm (0,p)).trans (by
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg p)] using
        mul_le_mul_of_nonneg_right hd (norm_nonneg ((0,p) : SpaceTime)))
  exact @exists_initializedNewtonTrialParticleFlow_of_background_paths T K B δ hT hK hB hδ hSmall
    Φ₀ v₀ v P₀ P univ isOpen_univ hv₀.contDiffOn hv.contDiffOn (subset_univ _) hFlow hStart
    hX hY hXF hYF hJets hDisp hX₂ hUnweighted

end ChaplyginBlowup.Acoustic
