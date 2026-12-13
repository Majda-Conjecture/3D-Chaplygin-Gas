import ChaplyginBlowup.ClosedFlowInverseJacobianLipschitz
import ChaplyginBlowup.ClosedFlowWeightedMapBudget

/-! Read the fixed Lipschitz constants of the actual parent maps before
choosing the packet frequency. The inverse differential is in parent labels. -/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

/-- The parent maps and the inverse of the forward differential use the
same first-order slice cap. Only the latter also uses order two. -/
theorem ClosedSlabFlowRegularity.preparedPacket_parentFlow_lipschitz
    {T : ℝ} {v : SpaceTime → Space} {Φ : ℝ → Space ≃ₜ Space}
    (hFlow : ClosedSlabFlowRegularity T (fun w => Φ w.1 w.2) v) (J K : ℝ≥0)
    (hFaces : ∀ t : Icc (0:ℝ) T,
      ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) :
    let X (w : SpaceTime) := Φ w.1 w.2
    (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ J ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ (t : Icc (0:ℝ) T) x, ‖iteratedFDeriv ℝ 2 (Φ t : Space → Space) x‖ ≤ K) →
    (∀ t : Icc (0:ℝ) T, LipschitzWith J (Φ t : Space → Space) ∧
      LipschitzWith J ((Φ t).symm : Space → Space)) ∧
    ∀ t : Icc (0:ℝ) T, LipschitzWith (J^2*K) (fun x => inverseFlowJacobian X (t,x)) := by
  intro X hJac hSecond
  refine ⟨?_,hFlow.inverseJacobian_lipschitz_of_spatialBounds J K (fun t => (hFaces t).1)
    (fun t x => (hJac t x).2) hSecond⟩
  intro t
  have hF := (hFaces t).1.differentiable (by simp)
  have hY := (hFaces t).2.differentiable (by simp)
  refine ⟨lipschitzWith_of_nnnorm_fderiv_le hF ?_,lipschitzWith_of_nnnorm_fderiv_le hY ?_⟩
  · intro x
    exact NNReal.coe_le_coe.mp (hJac t x).1
  · intro x
    apply NNReal.coe_le_coe.mp
    have hEq := inverseFlowJacobian_eq_fderiv_symm Φ t ((Φ t).symm x) hF hY
    rw [(Φ t).apply_symm_apply] at hEq
    rw [← hEq]
    exact (hJac t ((Φ t).symm x)).2

end ChaplyginBlowup.Acoustic
