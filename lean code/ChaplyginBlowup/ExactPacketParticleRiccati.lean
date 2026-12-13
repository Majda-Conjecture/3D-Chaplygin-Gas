import ChaplyginBlowup.ExactPacketSlowHessianRegularity
import ChaplyginBlowup.ClosedSlabFlowEvolution

/-! Along the corrected flow the closed-time Riccati rate is determined
by the same density as the history action. -/

noncomputable section
open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Spatial differentiation on a fixed time slice commutes with the
constant slow-pressure normalization. -/
theorem slowPressureSpatialHessian_eq_scaled (μ : ℝ) (f : Flow) (τ : ℝ) (x : Space) :
    slowPressureSpatialHessian μ f (τ,x) = (μ^2)⁻¹ •
      fderiv ℝ (gradient (fun y : Space => (1-((f.ρ (τ/μ) y)⁻¹)^2)/2)) x := by
  let p (y : Space) := (1-((f.ρ (τ/μ) y)⁻¹)^2)/2
  have scaled : (fun y : Space => (1-((f.ρ (τ/μ) y)⁻¹)^2)/(2*μ^2)) = (μ^2)⁻¹ • p := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev,p]
    ring
  have grad : gradient ((μ^2)⁻¹ • p) = (μ^2)⁻¹ • gradient p := by
    funext y
    simp only [gradient,fderiv_const_smul_field,Pi.smul_apply,map_smul]
  unfold slowPressureSpatialHessian
  rw [scaled,grad,fderiv_const_smul_field,Pi.smul_apply]

/-- No extension of the Euler equation across a physical time face is
needed for the one-sided momentum rate at that face. -/
theorem ExactPhysicalPacketCurvature.particle_velocity_gradient_rate
    {T U absolute budget : ℝ} {f : Flow} (physical : ExactPhysicalPacketCurvature T absolute budget f)
    {Φ : ℝ → Space ≃ₜ Space}
    (regular : ClosedSlabFlowRegularity U (fun w => Φ w.1 w.2) (Function.uncurry f.v))
    (window : U ≤ T) (a : Space) (t : Icc (0:ℝ) U) :
    let M (s : ℝ) := velocityJacobian (Function.uncurry f.v) (s,Φ s a)
    let H := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ t y)⁻¹)^2)/2)) (Φ t a)
    HasDerivWithinAt M (-(H+(M t).comp (M t))) (Icc 0 U) (t:ℝ) := by
  intro M H
  obtain ⟨c,v,_upper,hc,hv,_cs,_vs,field,_mass,_mom,dmom,_curvature⟩ := physical
  let Y (s : ℝ) : SpaceTime := (s,Φ s a)
  let A := velocityJacobian v
  have times (s : ℝ) (hs : s ∈ Icc 0 U) : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans window⟩
  have member : Y t ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) := ⟨times t t.property,mem_univ _⟩
  have same (s : ℝ) (hs : s ∈ Icc 0 U) : A (Y s) = M s := by
    change fderiv ℝ (fun y => v (s,y)) (Φ s a) = fderiv ℝ (f.v s) (Φ s a)
    exact congrArg (fun F : Space → Space => fderiv ℝ F (Φ s a))
      (funext fun y => (field ⟨s,times s hs⟩ y).2)
  have dy : HasDerivWithinAt Y (1,v (Y t)) (Icc 0 U) (t:ℝ) := by
    have speed := (field ⟨t,times t t.property⟩ (Φ t a)).2
    change v (Y t) = f.v t (Φ t a) at speed
    rw [speed]
    exact (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (regular.path_rate t a)
  have dA : Differentiable ℝ A := differentiableOn_univ.mp
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn).differentiableOn one_ne_zero)
  have rate : HasDerivWithinAt (A ∘ Y) (materialDerivative v A (Y t)) (Icc 0 U) (t:ℝ) :=
    (dA (Y t)).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) dy
  have pressure : velocityJacobian (spatialGradient (chaplyginEnthalpy (fun w => (c w)⁻¹))) (Y t) = H :=
    velocityJacobian_spatialGradient_enthalpy_of_slice_representative
      (c := fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (representative := c) (t:ℝ) (Φ t a)
      (fun _ => (hc.differentiable (by norm_num)).differentiableAt)
      (fun y => (field ⟨t,times t t.property⟩ y).1)
  have equation := materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo isOpen_univ hv.contDiffOn hc.contDiffOn (mem_univ (Y t))
  have identity : materialDerivative v A (Y t) = -(H+(M t).comp (M t)) := by
    change materialDerivative v A (Y t) = velocityJacobian (momentumResidual (fun w => (c w)⁻¹) v) (Y t) -
      velocityJacobian (spatialGradient (chaplyginEnthalpy (fun w => (c w)⁻¹))) (Y t)-A (Y t)*A (Y t) at equation
    rw [equation,dmom member,pressure,same t t.property]
    change 0-H-M t*M t = -(H+M t*M t)
    abel
  rw [identity] at rate
  exact rate.congr_of_mem (fun s hs => (same s hs).symm) t.property

end ChaplyginBlowup.Seed
