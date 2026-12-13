import ChaplyginBlowup.PiolaGramCoefficients
import ChaplyginBlowup.JacobiFixedProjection
import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.SlabSpatialTimeIntegral

/-! The actual two Piola coefficient fields and their joint Hilbert-space action. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 2400000 in
/-- The two operators multiplying the Piola derivative carry exactly the
two matrix fields in the manuscript, including the transpose. -/
theorem piolaJacobiSlabCoefficients {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (U J B : SlabEndomorphism T)
    (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hUt : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hJt : ActsAsSlabCoefficient J.adjoint (fun z => (velocityJacobian v (flowLift X z)).adjoint))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • 1))
    (hw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), 0 ≤ lagrangianMass X ρ (t,a)) :
    ActsAsSlabCoefficient (U.adjoint.comp U) (fun z =>
      piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)) ∧
    ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint - J + B).comp U)) (fun z =>
      piolaVelocityCoefficient (lagrangianMass X ρ z) (velocityJacobian X z)
        (velocityJacobian v (flowLift X z)) (b (flowLift X z))) := by
  constructor
  · apply slabCoefficient_congr _ (slabCoefficient_comp hUt hU)
    filter_upwards [hw] with t ht
    filter_upwards [ht] with a ha
    exact piolaKinetic_eq_scaledGram ha (velocityJacobian X (t,a))
  · apply slabCoefficient_congr _
      (slabCoefficient_comp hUt (slabCoefficient_comp (slabCoefficient_add (slabCoefficient_sub hJt hJ) hB) hU))
    filter_upwards [hw] with t ht
    filter_upwards [ht] with a ha
    rw [← mul_assoc]
    exact piolaVelocityCoefficient_eq_scaledGram ha (velocityJacobian X (t,a))
      (velocityJacobian v (flowLift X (t,a))) (b (flowLift X (t,a)))

set_option maxHeartbeats 4000000 in
/-- Changing the order of the actual (L^2) spaces gives the original
Gram multiplier plus the backward integral of the original drift multiplier. -/
theorem slabSpatialSlices_piolaJacobiOperator {T : ℝ} (hT : 0 ≤ T)
    (U J B : SlabEndomorphism T) {A₀ A₁ : SpaceTime → Space →L[ℝ] Space}
    (h₀ : MemLp A₀ ∞ (labelSlabMeasure T)) (h₁ : MemLp A₁ ∞ (labelSlabMeasure T))
    (hM₀ : ActsAsSlabCoefficient (U.adjoint.comp U) A₀)
    (hM₁ : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint - J + B).comp U)) A₁)
    (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (piolaJacobiOperator hT U J B u) =
      spaceFirstSlabMultiplier h₀ (slabSpatialSlices T u) +
      (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
        (spaceFirstSlabMultiplier h₁ (slabSpatialSlices T u)) := by
  let S := slabSpatialSlices T
  let e := slabL2Slices T
  let f := e.symm u
  have hf : e f = u := e.apply_symm_apply _
  have h₀' : spaceFirstSlabMultiplier h₀ (S u) = S (U.adjoint (U u)) := by
    rw [← hf]
    change spaceFirstSlabMultiplier h₀ (spaceFirstSlabEquiv T f) = _
    rw [spaceFirstSlabMultiplier_apply]
    have he := slabL2Slices_boundedL2Multiplier h₀ (U.adjoint.comp U) hM₀ f
    exact congrArg S he
  have h₁' : spaceFirstSlabMultiplier h₁ (S u) = S (U.adjoint ((J.adjoint - J + B) (U u))) := by
    rw [← hf]
    change spaceFirstSlabMultiplier h₁ (spaceFirstSlabEquiv T f) = _
    rw [spaceFirstSlabMultiplier_apply]
    have he := slabL2Slices_boundedL2Multiplier h₁ (U.adjoint.comp ((J.adjoint - J + B).comp U)) hM₁ f
    exact congrArg S he
  let a := U.adjoint (U u)
  let b := U.adjoint ((J.adjoint - J + B) (U u))
  let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
  calc
    S (piolaJacobiOperator hT U J B u) = S a + S (timeBackwardIntegral hT b) := by
      simp only [piolaJacobiOperator,add_apply,comp_apply,map_add,a,b]
    _ = S a + I (S b) := congrArg (S a + ·) (slabSpatialSlices_timeBackwardIntegral hT b)
    _ = _ := congrArg₂ (fun x y => x + I y) h₀'.symm h₁'.symm

end ChaplyginBlowup.Acoustic
