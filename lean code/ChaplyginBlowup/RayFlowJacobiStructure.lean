import ChaplyginBlowup.RayChaplyginFlow
import ChaplyginBlowup.RayHistoryPulledMomentum
import ChaplyginBlowup.AcousticWeightedCoefficientTransport

/-! The second matrix equation and conserved skew form on an actual
Chaplygin particle flow. The Hessian is the physical enthalpy Hessian. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ w ∈ U, ρ w ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMom : ∀ w ∈ U, momentumResidual ρ v w = 0)

include hO hU hX hv hρ hρ₀ hmap hflow hMom in
/-- The time derivative of the actual deformation velocity is the physical
enthalpy Hessian times that same deformation, with the Chaplygin sign. -/
theorem flowJacobian_time_second_hasDerivAt {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => directional (1, 0) (velocityJacobian X) (s, a))
      (-((velocityJacobian (spatialGradient (chaplyginEnthalpy ρ))
          (flowLift X (t, a))).comp (velocityJacobian X (t, a)))) t := by
  have hD := directional_contDiffOn hO ((1, 0) : SpaceTime)
    (velocityJacobian_contDiffOn hO hX)
  have h := hasDerivAt_timeSlice (z := (t, a))
    ((hD.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp))
  rwa [flowJacobian_time_second_of_exact_momentum hO hU hX hv hρ hρ₀
    hmap hflow hMom ht] at h

include hO hU hX hv hρ hρ₀ hmap hflow hMom in
/-- The skew form used in the transverse history action is constant on the
actual initialized flow, and is fixed by the original velocity gradient. -/
theorem flowJacobian_historySkew_constant (hinit : ∀ a, X (0, a) = a)
    {T t : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (ht : t ∈ Icc 0 T) :
    Ray.historySkew (velocityJacobian X (t, a))
        (directional (1, 0) (velocityJacobian X) (t, a)) =
      (velocityJacobian v (0, a)).adjoint - velocityJacobian v (0, a) := by
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun r => Ray.historySkew (velocityJacobian X (r, a))
        (directional (1, 0) (velocityJacobian X) (r, a))) 0 s := by
    have hF := hasDerivAt_timeSlice (z := (s, a))
      (((velocityJacobian_contDiffOn hO hX).contDiffAt
        (hO.mem_nhds (hSlab s hs))).differentiableAt (by simp))
    exact Ray.historySkew_hasDerivAt_zero hF
      (flowJacobian_time_second_hasDerivAt hO hU hX hv hρ hρ₀ hmap hflow hMom
        (hSlab s hs))
      (spatialHessian_adjoint_eq hU hh (hmap (hSlab s hs)))
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (mem_Icc_of_Ico hs)).hasDerivWithinAt.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) t ht
  rw [hconst]
  have hF₀ : velocityJacobian X (0, a) = 1 := by
    change fderiv ℝ (fun b => X (0, b)) a = _
    rw [show (fun b => X (0, b)) = id from funext hinit, fderiv_id]
    rfl
  have hdF₀ := flowJacobian_time hO hU hX hv hmap hflow
    (hSlab 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  have hLift₀ : flowLift X (0, a) = (0, a) := by
    change (0, X (0, a)) = (0, a)
    rw [hinit]
  rw [hF₀, hLift₀, one_def, comp_id] at hdF₀
  simp only [Ray.historySkew, hdF₀, hF₀, adjoint_one]
  change (velocityJacobian v (0, a)).adjoint * 1 -
    1 * velocityJacobian v (0, a) = _
  rw [mul_one, one_mul]

end Flow

end ChaplyginBlowup.Acoustic
