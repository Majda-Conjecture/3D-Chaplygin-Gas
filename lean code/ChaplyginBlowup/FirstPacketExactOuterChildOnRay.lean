import ChaplyginBlowup.FirstPacketCorrectedOuterChild
import ChaplyginBlowup.FirstPacketSelectedSeedExactStateFlow

/-! Keep the new exact outer layer in the readout of its original finite
prefix, with the actual center frame of the old solution at the target. -/

noncomputable section
open Set InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 18000000 in
/-- The actual finite sum and Newton correction belonging to a specified child. -/
def IsFirstPacketExactOuterChild
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
    {freq R : ℝ} (hf : 1 ≤ freq) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ) (child : ExactOuterLayer μ z 1) : Prop :=
  let D := ray.data
  child.target = D.targetTime/μ ∧
  child.target = old.target+(outerFrameScale z 1/Real.sqrt (old.tilt*old.coupling*outerShearSize z 0))/μ ∧
  child.parentGradient = μ⁻¹ • fderiv ℝ (old.flow.v child.target) 0 ∧
  ‖child.parentGradient‖ ≤ 96*outerShearSize z 0 ∧
  child.normal = unit (D.r D.center D.targetTime) ∧
  child.amplitudeDirection = unit (D.w D.center D.targetTime) ∧
  child.coupling = D.nextCoupling ∧ child.tilt = D.nextTilt ∧
  FirstOuterRayPreparedNewtonData (u := old.flow) ray hμ N b hb Rmean U freq hf Pparent P₀ Yquarter ε
    (fun Z => FirstPacketSpatialHessianBounds (S/μ) μ X z (max Ch 96) (1/16) Z ∧
      FirstPacketExactStateFlowAtRadius ray.time_pos hf hR q bLin b hb N Z child.flow
        2 (1/32) 1 εsolver Csolver Bphys γ Cq Dq)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 18000000 in
def FirstPacketExactOuterChildOnRay
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
    {freq R : ℝ} (hf : 1 ≤ freq) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ) : Prop :=
  ∃ child : ExactOuterLayer μ z 1, IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N
    Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem FirstOuterRayPreparedNewtonData.first_corrected_outer_child
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
    (hμ : 0 < μ) (hz : 0 < z) (seed : old.IsManuscriptSeed)
    (target : ray.data.targetTime = outerSlowWidth z 0)
    (window : S = ray.data.targetTime+6*outerSlowWidth z 1)
    (theta : ray.data.Θ ≤ 4*(z^4)^2)
    (coupling : ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2)
    (tilt : ray.data.nextTilt*(outerFrameScale z 1)^2 ∈ Icc (1/2:ℝ) 2)
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (prepared : FirstOuterRayPreparedNewtonData (u := old.flow) ray hμ N b hb Rmean U freq hf Pparent P₀ Yquarter ε
      (FirstPacketCorrectedStateOnFiniteSum ray.time_pos hf hR q bLin b hb N μ X z Ch εsolver Csolver Bphys γ Cq Dq)) :
    FirstPacketExactOuterChildOnRay ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter ε X Ch
      εsolver Csolver Bphys γ Cq Dq := by
  obtain ⟨F,F₁,V,V₁,geometry,hEnd,a,profiles,leading,hg,hg₀,P,parity,second,cost,finite,
    low,graphs,radial,phase⟩ := prepared
  obtain ⟨hessian,actual,correct⟩ := finite
  obtain ⟨child,same,time,clock,matrix,cap,normal,amplitude,entry,ratio⟩ :=
    FirstPacketExactStateFlowAtRadius.exists_first_outer_child ray hμ hz seed target window theta coupling tilt correct
  refine ⟨child,time,clock,matrix,cap,normal,amplitude,entry,ratio,
    F,F₁,V,V₁,geometry,hEnd,a,profiles,leading,hg,hg₀,P,parity,second,cost,?_,low,graphs,radial,phase⟩
  exact ⟨hessian,same.symm ▸ correct⟩

end ChaplyginBlowup.Seed
