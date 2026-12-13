import ChaplyginBlowup.ClosedSlabParticleSpatialJetsC1
import ChaplyginBlowup.ClosedSlabInverseSpatialJetsC1
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths

/-! Identify the closed-slab variation and inverse readouts with the actual
flow in the Jacobi solution. Spatial differentiability of the inverse follows
from the invertible Jacobian of this flow. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 12000000 in
theorem exists_closedSlabActualFlowGeometry {T : ℝ} (hT : 0 < T)
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space)
    (L K : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    (∀ x, X (0,x) = x) →
    (∀ (t : I) x, HasDerivWithinAt (fun r => X (r,x)) (v (t,X (t,x))) I (t:ℝ)) →
    ContinuousOn v S →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : I) x => v (t,x))) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ (t : I) x, (Piola.jacobian (fun a => X (t,a)) x).det ≠ 0) →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    ∃ (A : SmoothTimeField I Space Space) (path : Space → Trace T Space),
      ContDiff ℝ ∞ path ∧
      (∀ (t : I) x, A.field t x = v (t,x)) ∧
      (∀ a (t : I), path a t = X (t,a)) ∧
      (∀ a, path a = (ContinuousLinearMap.const ℝ I) a+
        integral T hT.le (A.superposition (path a))) ∧
      ClosedSlabFlowRegularity T X v ∧ ContDiffOn ℝ 1 X S ∧ ContDiffOn ℝ 1 Y S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime =>
        iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime =>
        iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2) S) := by
  intro I S X Y hStart hOde hCv hVs hWords hVgrad hJac hInvBound
  obtain ⟨A,path,hPath,hField,hRep,hInt⟩ := exists_particle_paths_of_closed_flow
    (X := X) (v := v) hT.le L.coe_nonneg (fun t ht x => hOde ⟨t,ht⟩ x)
    hStart hVs hWords hVgrad
  have hXs (t : I) : ContDiff ℝ ∞ (fun x => X (t,x)) := by
    let Eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    have he : Eval ∘ path = (fun x => X (t,x)) := funext fun a => hRep a t
    rw [← he]
    exact Eval.contDiff.comp hPath
  have hInv (t : I) (x : Space) : IsUnit (velocityJacobian X (t,x)) := by
    let D := (velocityJacobian X (t,x) : Space →ₗ[ℝ] Space)
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    change IsUnit D
    rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have he : (Piola.jacobian (fun a => X (t,a)) x).det = LinearMap.det D := by
      rw [Piola.jacobian_eq_matrix ((hXs t).differentiable (by simp) x)]
      exact LinearMap.det_toMatrix _ _
    rw [← he]
    exact hJac t x
  have hFlow := closedSlabFlowRegularity_of_particlePaths hT A hPath hRep hField hInt hInv
  have hYs (t : I) : ContDiff ℝ ∞ (fun x => Y (t,x)) := by
    let U (a : Space) : Space ≃L[ℝ] Space :=
      ContinuousLinearEquiv.unitsEquiv ℝ Space (hInv t a).unit
    have hU (a : Space) : (U a : Space →L[ℝ] Space) = velocityJacobian X (t,a) :=
      (hInv t a).unit_spec
    apply (Φ t).contDiff_symm (f₀' := U) _ (hXs t)
    intro a
    rw [hU a]
    exact ((hXs t).differentiable (by simp) a).hasFDerivAt
  have hXinv (t : ℝ) (x : Space) : X (t,Y (t,x)) = x := (Φ t).apply_symm_apply x
  have hYinv (t : ℝ) (a : Space) : Y (t,X (t,a)) = a := (Φ t).symm_apply_apply a
  have hYjac (t : I) (x : Space) : fderiv ℝ (fun y => Y (t,y)) x =
      inverseFlowJacobian X (t,Y (t,x)) := by
    let J := velocityJacobian X (t,Y (t,x))
    let E := fderiv ℝ (fun y => Y (t,y)) x
    have hD : HasFDerivAt ((fun a => X (t,a)) ∘ (fun y => Y (t,y))) (J*E) x :=
      (((hXs t).differentiable (by simp) (Y (t,x))).hasFDerivAt).comp x
        (((hYs t).differentiable (by simp) x).hasFDerivAt)
    have hId : ((fun a => X (t,a)) ∘ (fun y => Y (t,y))) = _root_.id := funext fun y => hXinv t y
    rw [hId] at hD
    have hJE : J*E = 1 := by
      rw [ContinuousLinearMap.one_def]
      exact hD.unique (hasFDerivAt_id x)
    change E = Ring.inverse J
    calc
      E = (Ring.inverse J*J)*E := by rw [Ring.inverse_mul_cancel _ (hInv t (Y (t,x))),one_mul]
      _ = Ring.inverse J := by rw [mul_assoc,hJE,mul_one]
  have hYL (t : ℝ) (ht : t ∈ I) : LipschitzWith K (fun x => Y (t,x)) := by
    let u : I := ⟨t,ht⟩
    apply lipschitzWith_of_nnnorm_fderiv_le ((hYs u).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fun y => Y (t,y)) x‖ ≤ K
    rw [hYjac u x]
    exact hInvBound u (Y (t,x))
  have hYc := continuousOn_inverseFlow_of_uniformSpatialLipschitz
    hFlow.continuous_position hYL (fun t _ => hXinv t) (fun t _ => hYinv t)
  have hX1 := hFlow.contDiffOn_one hT hCv (fun t => (hXs t).differentiable (by simp))
  have hY1 := hFlow.contDiffOn_one_inverse hT hCv hYc
    (fun t => (hXs t).differentiable (by simp)) (fun t _ => hXinv t)
  have hXj := particlePath_spatialJets_contDiffOn_one hT A hPath hRep hInt
  have hYj := inverseFlow_spatialJets_contDiffOn_one Φ hXj hY1 hXs hYs hInv
  exact ⟨A,path,hPath,hField,hRep,hInt,hFlow,hX1,hY1,hXs,hYs,hXj,hYj⟩

end ChaplyginBlowup.Acoustic
