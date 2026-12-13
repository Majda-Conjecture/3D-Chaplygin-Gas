import ChaplyginBlowup.JacobiKinematics
import ChaplyginBlowup.LagrangianFlowBounds

/-! The ray's second matrix equation comes from the actual Chaplygin force. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem time_velocityJacobian_comm {O : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) :
    EqOn (directional (1,0) (velocityJacobian X))
      (velocityJacobian (directional (1,0) X)) O := by
  intro z hz
  have hD := directional_contDiffOn hO ((1,0) : SpaceTime) hX
  have hJ := ((velocityJacobian_contDiffOn hO hX).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro e
  let ev := ContinuousLinearMap.apply ℝ Space e
  have he : EqOn (ev ∘ velocityJacobian X) (directional (0,e) X) O :=
    fun w hw => velocityJacobian_apply
      ((hX.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)) e
  change ev (directional (1,0) (velocityJacobian X) z) =
    velocityJacobian (directional (1,0) X) z e
  rw [← directional_map ev (1,0) hJ,directional_congr hO (1,0) he hz,
    directional_comm hO (1,0) (0,e) hX hz,
    velocityJacobian_apply ((hD.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]

set_option maxHeartbeats 2400000 in
/-- For an exact Chaplygin flow the physical Hessian of the enthalpy
multiplies the space Jacobian in its second derivative equation. -/
theorem flowJacobian_time_second_of_exact_momentum {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ w ∈ U, ρ w ≠ 0)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ w ∈ U, momentumResidual ρ v w = 0)
    {z : SpaceTime} (hz : z ∈ O) :
    directional (1,0) (directional (1,0) (velocityJacobian X)) z =
      -((velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X z)).comp
        (velocityJacobian X z)) := by
  let g := spatialGradient (chaplyginEnthalpy ρ)
  have hg : ContDiffOn ℝ ∞ g U := spatialGradient_contDiffOn hU
    ((contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2)
  have hDiff (w : SpaceTime) (hw : w ∈ O) : DifferentiableAt ℝ X w :=
    (hX.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  have hAcc : EqOn (directional (1,0) (directional (1,0) X))
      ((-g) ∘ flowLift X) O := by
    intro w hw
    rw [directional_congr hO (1,0) hFlow hw,
      directional_flowLift_time (hDiff w hw)
        ((hv.contDiffAt (hU.mem_nhds (hMap hw))).differentiableAt (by simp)) (hFlow hw)]
    exact eq_neg_of_add_eq_zero_left (hMom (flowLift X w) (hMap hw))
  rw [directional_congr hO (1,0) (time_velocityJacobian_comm hO hX) hz,
    time_velocityJacobian_comm hO (directional_contDiffOn hO (1,0) hX) hz]
  have hA := directional_contDiffOn hO (1,0) (directional_contDiffOn hO (1,0) hX)
  have hg' := (hg.contDiffAt (hU.mem_nhds (hMap hz))).differentiableAt (by simp)
  have hNeg : velocityJacobian (-g) (flowLift X z) =
      -velocityJacobian g (flowLift X z) := by
    apply ContinuousLinearMap.ext
    intro e
    rw [neg_apply,velocityJacobian_apply hg'.neg,velocityJacobian_apply hg']
    simp only [directional,fderiv_neg,neg_apply]
  apply ContinuousLinearMap.ext
  intro e
  rw [neg_apply,comp_apply,
    velocityJacobian_apply ((hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
    directional_congr hO (0,e) hAcc hz,directional_flowLift_space (hDiff z hz) hg'.neg,
    hNeg,neg_apply]

end ChaplyginBlowup.Acoustic
