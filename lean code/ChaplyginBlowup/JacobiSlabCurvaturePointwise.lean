import ChaplyginBlowup.JacobiLabelPiolaTests

/-! The pointwise curvature identity gives the same operator identity
in the actual fixed Piola weak equation at finite time regularity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

theorem slabJacobiCurvature_eq_of_pointwise {T : ℝ}
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hCurv : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y))
    {K Γ J J' : SlabEndomorphism T}
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hΓ : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hJ' : ActsAsSlabCoefficient J' (materialDerivative v (velocityJacobian v) ∘ flowLift X))
    (u : TimeL2 T SpatialL2) :
    K u = Γ (J u)+Γ (J u)-(J' u+J (J u)) := by
  have hΓJ := slabCoefficient_comp hΓ hJ
  have hRest := slabCoefficient_add hJ' (slabCoefficient_comp hJ hJ)
  have hAll := slabCoefficient_sub (slabCoefficient_add hΓJ hΓJ) hRest
  have hEq : K = Γ.comp J+Γ.comp J-(J'+J.comp J) := by
    apply slabCoefficient_unique hK
    apply slabCoefficient_congr _ hAll
    filter_upwards [hCurv] with t ht
    filter_upwards [ht] with a ha
    rw [show (jacobiCurvature ρ v ∘ flowLift X) (t,a) = _ from ha]
    apply ContinuousLinearMap.ext
    intro x
    simp only [Function.comp_apply,halfMassResidualCoefficient,mul_apply_eq_comp,add_apply,sub_apply,
      smul_apply,one_apply_eq_self,← add_smul,add_halves]
  exact DFunLike.congr_fun hEq u

end ChaplyginBlowup.Acoustic
