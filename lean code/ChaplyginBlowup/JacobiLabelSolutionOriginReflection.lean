import ChaplyginBlowup.JacobiLabelFormsOriginReflection

/-! Both variational equations hold on the original graph. The coercive
two-endpoint problem identifies the reflected displacement by uniqueness. -/

noncomputable section

open Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6000000 in
theorem SolvesJacobiLabel.originReflection {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    {G₀ G₁ G₀' G₁' : SpaceTime → Space} {z : Graph T SpatialL2}
    (hz : solvesJacobiLabel X v ρ b G₀ G₁ z)
    (hX : ∀ᵐ t ∂timeMeasure T, ∀ a,
      inverseFlowJacobian X (t,-a) = inverseFlowJacobian X (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (hK : ∀ᵐ t ∂timeMeasure T, ∀ a,
      jacobiCurvature ρ v (flowLift X (t,-a)) = jacobiCurvature ρ v (flowLift X (t,a)))
    (hB : ∀ᵐ t ∂timeMeasure T, ∀ a, b (flowLift X (t,-a)) = b (flowLift X (t,a)))
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ a,
      velocityJacobian v (flowLift X (t,-a)) = velocityJacobian v (flowLift X (t,a)))
    (h₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G₀' (flowLift X (t,a)) = -G₀ (flowLift X (t,-a)))
    (h₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G₁' (flowLift X (t,a)) = -G₁ (flowLift X (t,-a))) :
    solvesJacobiLabel X v ρ b G₀' G₁' (jacobiGraphReflection T z) := by
  refine ⟨IsJacobiLabelTest.originReflection hz.1 hX,?_⟩
  intro w hw
  let W := jacobiGraphReflection T w
  have hw' : isJacobiLabelTest X W := IsJacobiLabelTest.originReflection hw hX
  have hForm := jacobiLabelForm_originReflection hMass hK hB hA z W
  have hSources := jacobiLabelSources_originReflection hMass h₀ h₁ W
  have hW : jacobiGraphReflection T W = w := jacobiGraphReflection_involutive T w
  rw [hW] at hForm hSources
  exact hForm.trans ((hz.2 W hw').trans hSources.symm)

end ChaplyginBlowup.Acoustic
