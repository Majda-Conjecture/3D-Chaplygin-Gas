import ChaplyginBlowup.ManuscriptNewtonTrialFlowFromSmallVelocity

/-! The inverse differential in the old labels varies at the rate given
by the old inverse norm and the actual second derivative of the flow. -/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.inverseJacobian_lipschitz_of_spatialBounds
    {T : ℝ} {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (J H : ℝ≥0) (hX : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hInv : ∀ (t : Icc (0:ℝ) T) x, ‖inverseFlowJacobian X (t,x)‖ ≤ J)
    (hSecond : ∀ (t : Icc (0:ℝ) T) x, ‖iteratedFDeriv ℝ 2 (fun y => X (t,y)) x‖ ≤ H) :
    ∀ t : Icc (0:ℝ) T, LipschitzWith (J^2*H) (fun x => inverseFlowJacobian X (t,x)) := by
  intro t
  let F (x : Space) := velocityJacobian X (t,x)
  let G (x : Space) := inverseFlowJacobian X (t,x)
  have hF' : ContDiff ℝ ∞ F := (hX t).fderiv_right (by simp)
  have hF : Differentiable ℝ F := hF'.differentiable (by simp)
  have hG : Differentiable ℝ G := by
    intro x
    obtain ⟨u,hu⟩ := hFlow.jacobian_isUnit t x
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at h
    exact (h.comp x (hF x).hasFDerivAt).differentiableAt
  apply lipschitzWith_of_nnnorm_fderiv_le hG
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ G x‖ ≤ (J:ℝ)^2*(H:ℝ)
  have hF₂ : ‖fderiv ℝ F x‖ ≤ H := by
    change ‖fderiv ℝ (fderiv ℝ (fun y => X (t,y))) x‖ ≤ _
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hSecond t x
  have hNorm : ‖fderiv ℝ G x‖ ≤ ‖G x‖^2*‖fderiv ℝ F x‖ :=
    norm_fderiv_inverseFlowJacobian_le (hF x) (hFlow.jacobian_isUnit t x)
  exact hNorm.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hInv t x) 2) hF₂
    (norm_nonneg (fderiv ℝ F x)) (sq_nonneg (J:ℝ)))

end ChaplyginBlowup.Acoustic
