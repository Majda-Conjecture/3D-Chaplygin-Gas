import ChaplyginBlowup.RayFlowJacobiStructure
import ChaplyginBlowup.LagrangianMassTransport

/-! The Riccati equation along the actual Chaplygin flow. Its Hessian
and velocity gradient come from the same original momentum equation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

/-- Differentiate the original exact momentum equation along a particle
trajectory. No independent matrix Riccati equation is assumed. -/
theorem particleFlow_velocityJacobian_riccati {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ w ∈ U, ρ w ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMom : ∀ w ∈ U, momentumResidual ρ v w = 0)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => velocityJacobian v (flowLift X (s, a)))
      (-(velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a)) +
        (velocityJacobian v (flowLift X (t, a))).comp
          (velocityJacobian v (flowLift X (t, a))))) t := by
  let z := flowLift X (t, a)
  let g := spatialGradient (chaplyginEnthalpy ρ)
  have hz : z ∈ U := hmap ht
  have hg : ContDiffOn ℝ ∞ g U := spatialGradient_contDiffOn hU
    ((contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2)
  have hDv := materialDerivative_contDiffOn hU hv hv
  have hEq : EqOn (materialDerivative v v) (-g) U :=
    fun w hw => eq_neg_of_add_eq_zero_left (hMom w hw)
  have hJac : velocityJacobian (materialDerivative v v) z = -velocityJacobian g z := by
    apply ContinuousLinearMap.ext
    intro e
    rw [neg_apply,
      velocityJacobian_apply ((hDv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),
      directional_congr hU (0, e) hEq hz,
      velocityJacobian_apply ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
    simp only [directional, fderiv_neg, neg_apply]
  have hMat := velocityJacobian_materialDerivative hU hv hz
  rw [hJac] at hMat
  have hR : materialDerivative v (velocityJacobian v) z =
      -(velocityJacobian g z + (velocityJacobian v z).comp (velocityJacobian v z)) := by
    change materialDerivative v (velocityJacobian v) z =
      -(velocityJacobian g z + velocityJacobian v z * velocityJacobian v z)
    have hAdd : materialDerivative v (velocityJacobian v) z +
        (velocityJacobian g z + velocityJacobian v z * velocityJacobian v z) = 0 := by
      calc
        _ = (materialDerivative v (velocityJacobian v) z +
          velocityJacobian v z * velocityJacobian v z) + velocityJacobian g z := by abel
        _ = 0 := by rw [← hMat, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left hAdd
  have h := hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv) ht
  change HasDerivAt _ (materialDerivative v (velocityJacobian v) z) t at h
  rwa [hR] at h

end ChaplyginBlowup.Acoustic
