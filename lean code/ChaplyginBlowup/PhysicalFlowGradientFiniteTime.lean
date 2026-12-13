import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.PhysicalFlowMassFamily
import ChaplyginBlowup.JacobiKinematics

/-! Differentiate the physical momentum residual once. This gives the first
spatial words of the material derivative of the actual velocity Jacobian
from the sound speed, velocity and derivative of the momentum residual. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 1600000 in
theorem materialVelocityJacobian_firstWords_of_finiteTimeResidual {T : ℝ} {U : Set SpaceTime}
    (hU : IsOpen U) (hS : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c U) (hv : ContDiffOn ℝ 2 v U)
    (hcs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hvs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hes : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x =>
      velocityJacobian (momentumResidual (fun z => (c z)⁻¹) v) (t,x)))
    (hC : HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : Icc (0:ℝ) T) x => c (t,x)))
    (hV : HasContinuousBoundedSpatialDerivativesTo 2 (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hE : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x =>
      velocityJacobian (momentumResidual (fun z => (c z)⁻¹) v) (t,x))) :
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => materialDerivative v (velocityJacobian v) (t,x))) ∧
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x =>
      materialDerivative v (velocityJacobian v) (t,x)) := by
  let I := Icc (0:ℝ) T
  let ρ (z : SpaceTime) := (c z)⁻¹
  let e := momentumResidual ρ v
  let h := chaplyginEnthalpy ρ
  let A := velocityJacobian v
  have hForm : h = fun z => (1-(c z)^2)/2 := funext fun z => by simp [h,chaplyginEnthalpy,ρ]
  have hh : ContDiffOn ℝ 2 h U := by
    rw [hForm]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  let cc (t : I) (x : Space) := c (t,x)
  have hcc (t : I) : ContDiff ℝ ∞ (cc t) := hcs t
  have hhs (t : I) : ContDiff ℝ ∞ (fun x => h (t,x)) := by
    rw [hForm]
    exact (contDiff_const.sub ((hcc t).pow 2)).div_const 2
  have hProd : HasContinuousBoundedSpatialDerivativesTo 3 (fun t x => cc t x*cc t x) :=
    hC.bilinear (ContinuousLinearMap.mul ℝ ℝ) hC hcc hcc
  let a (t : I) (x : Space) := 1-cc t x*cc t x
  have ha : HasContinuousBoundedSpatialDerivativesTo 3 a :=
    (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)).sub hProd (fun _ => contDiff_const)
      (fun t => (hcc t).mul (hcc t))
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight (2:ℝ)⁻¹
  have hH : HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => h (t,x)) := by
    have hb := ha.map B (fun t => contDiff_const.sub ((hcc t).mul (hcc t)))
    simpa only [B,smulRight_apply,id_apply,smul_eq_mul,hForm,cc,a,pow_two,div_eq_mul_inv] using hb
  let R := (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hGrad (t : I) : (fun x => spatialGradient h (t,x)) = fun x => R (fderiv ℝ (fun y => h (t,y)) x) :=
    funext fun x => spatialGradient_slice ((hh.contDiffAt (hU.mem_nhds (hS ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num))
  have hGradSlice (t : I) : ContDiff ℝ ∞ (fun x => spatialGradient h (t,x)) := by
    rw [hGrad t]
    exact R.contDiff.comp ((hhs t).fderiv_right (by simp))
  have hGradWords : HasContinuousBoundedSpatialDerivativesTo 2 (fun (t : I) x => spatialGradient h (t,x)) := by
    rw [funext hGrad]
    exact (hH.fderiv hhs).map R (fun t => (hhs t).fderiv_right (by simp))
  have hHess : HasContinuousBoundedSpatialDerivativesTo 1
      (fun (t : I) x => velocityJacobian (spatialGradient h) (t,x)) := hGradWords.fderiv hGradSlice
  have hA : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => A (t,x)) := hV.fderiv hvs
  have hAs (t : I) : ContDiff ℝ ∞ (fun x => A (t,x)) := (hvs t).fderiv_right (by simp)
  have hSquare : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => A (t,x)*A (t,x)) :=
    hA.bilinear (ContinuousLinearMap.compL ℝ Space Space Space) hA hAs hAs
  have hEq (t : I) (x : Space) : materialDerivative v A (t,x) =
      velocityJacobian e (t,x)-velocityJacobian (spatialGradient h) (t,x)-A (t,x)*A (t,x) := by
    let z : SpaceTime := (t,x)
    have hx : z ∈ U := hS ⟨t.property,mem_univ x⟩
    exact materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo hU hv hc hx
  have hh' (t : I) : ContDiff ℝ ∞ (fun x => velocityJacobian (spatialGradient h) (t,x)) :=
    (hGradSlice t).fderiv_right (by simp)
  have hEqual : (fun (t : I) x => materialDerivative v A (t,x)) =
      (fun (t : I) x => velocityJacobian e (t,x) -
        velocityJacobian (spatialGradient h) (t,x) - A (t,x)*A (t,x)) :=
    funext fun t => funext (hEq t)
  refine ⟨?_, ?_⟩
  · intro t
    rw [funext (hEq t)]
    exact ((hes t).sub (hh' t)).sub ((hAs t).mul (hAs t))
  · change HasContinuousBoundedSpatialDerivativesTo 1
      (fun (t : I) x => materialDerivative v A (t,x))
    rw [hEqual]
    exact (hE.sub hHess hes hh').sub hSquare (fun t => (hes t).sub (hh' t))
      (fun t => (hAs t).mul (hAs t))

end ChaplyginBlowup.Acoustic
