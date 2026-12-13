import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSlabFlowRates
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The second time derivatives of the initialized position and the
two Jacobians, with within derivatives at both endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.second_time_rates {T : ℝ} {X v : SpaceTime → Space}
    (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v) :
    let I := Icc (0:ℝ) T
    let A := velocityJacobian v ∘ flowLift X
    let A₁ := materialDerivative v (velocityJacobian v) ∘ flowLift X
    let F := velocityJacobian X
    let G := inverseFlowJacobian X
    ∀ (t : I) x,
      HasDerivWithinAt (fun s => v (flowLift X (s,x))) (materialDerivative v v (flowLift X (t,x))) I t ∧
      HasDerivWithinAt (fun s => A (s,x)) (A₁ (t,x)) I t ∧
      HasDerivWithinAt (fun s => A (s,x)*F (s,x))
        ((A₁ (t,x)+A (t,x)*A (t,x))*F (t,x)) I t ∧
      HasDerivWithinAt (fun s => -(G (s,x)*A (s,x)))
        (G (t,x)*(A (t,x)*A (t,x)-A₁ (t,x))) I t := by
  intro I A A₁ F G t x
  let z := flowLift X (t,x)
  have hLift : HasDerivWithinAt (fun s => flowLift X (s,x)) (1,v z) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hFlow.path_rate t x)
  have hV := (hv.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hLift
  have hJac : ContDiffAt ℝ 1 (velocityJacobian v) z :=
    (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn).contDiffAt (isOpen_univ.mem_nhds (mem_univ z))
  have hA : HasDerivWithinAt (fun s => A (s,x)) (A₁ (t,x)) I (t:ℝ) :=
    (hJac.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hLift
  have hF : HasDerivWithinAt (fun s => F (s,x)) (A (t,x)*F (t,x)) I (t:ℝ) :=
    hFlow.jacobian_rate t x
  have hG : HasDerivWithinAt (fun s => G (s,x)) (-(G (t,x)*A (t,x))) I (t:ℝ) :=
    inverseFlowJacobian_hasDerivWithinAt_of_jacobian (hFlow.jacobian_rate t x) (hFlow.jacobian_isUnit t x)
  refine ⟨hV,hA,?_,?_⟩
  · exact (hA.mul hF).congr_deriv (by rw [add_mul,mul_assoc])
  · exact ((hG.mul hA).neg).congr_deriv (by
      apply ContinuousLinearMap.ext
      intro w
      change -(-(G (t,x) (A (t,x) (A (t,x) w)))+G (t,x) (A₁ (t,x) w)) =
        G (t,x) (A (t,x) (A (t,x) w)-A₁ (t,x) w)
      rw [map_sub]
      abel)

end ChaplyginBlowup.Acoustic
