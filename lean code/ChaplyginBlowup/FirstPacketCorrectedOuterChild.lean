import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius
import ChaplyginBlowup.FirstPacketTargetFrameOnActualRay

/-! The first corrected physical field with the target and frame read on
its parent. All field assertions below refer to this exact correction. -/

noncomputable section
open Set MeasureTheory InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem FirstPacketExactStateFlowAtRadius.exists_first_outer_child
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
    (hμ : 0 < μ) (hz : 0 < z) (seed : old.IsManuscriptSeed)
    (target : ray.data.targetTime = outerSlowWidth z 0)
    (window : S = ray.data.targetTime+6*outerSlowWidth z 1)
    (theta : ray.data.Θ ≤ 4*(z^4)^2)
    (coupling : ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2)
    (tilt : ray.data.nextTilt*(outerFrameScale z 1)^2 ∈ Icc (1/2:ℝ) 2)
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Z₀ : SpaceTime → SoundState} {corrected : Flow} {Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ}
    (data : FirstPacketExactStateFlowAtRadius ray.time_pos hf hR q bLin b hb N Z₀ corrected
      Cinv κ₀ Qmax ε C Bphys γ Cq Dq) :
    let D := ray.data
    ∃ child : ExactOuterLayer μ z 1,
      child.flow = corrected ∧ child.target = D.targetTime/μ ∧
      child.target = old.target+(outerFrameScale z 1/Real.sqrt (old.tilt*old.coupling*outerShearSize z 0))/μ ∧
      child.parentGradient = μ⁻¹ • fderiv ℝ (old.flow.v child.target) 0 ∧
      ‖child.parentGradient‖ ≤ 96*outerShearSize z 0 ∧
      child.normal = unit (D.r D.center D.targetTime) ∧
      child.amplitudeDirection = unit (D.w D.center D.targetTime) ∧
      child.coupling = D.nextCoupling ∧ child.tilt = D.nextTilt := by
  intro D
  let t := D.targetTime/μ
  let M := D.M D.center D.targetTime
  let n := unit (D.r D.center D.targetTime)
  let e := unit (D.w D.center D.targetTime)
  obtain ⟨clock,matrix,cap,hn,he,orthogonal,entry,ratio⟩ :=
    ray.first_target_frame_on_exact_parent hμ hz seed target theta
  obtain ⟨_slice,_base,_rep,_reflect,_finite,_price,_trial,_z,_u,_U,_ζ,_identity,solves,_initial,
    ⟨Mf,weighted⟩,regularity,parity,_⟩ := data
  have fullTime : t+6*outerSlowWidth z 1/μ = S/μ := by
    change D.targetTime/μ+6*outerSlowWidth z 1/μ = S/μ
    rw [← add_div,← window]
  let child : ExactOuterLayer μ z 1 := {
    flow := corrected, target := t, parentGradient := M, normal := n, amplitudeDirection := e
    normalUnit := hn, amplitudeUnit := he, perpendicular := orthogonal
    couplingRange := by rw [entry]; exact coupling
    tiltRange := by rw [entry,ratio]; exact tilt
    solves := by rw [fullTime]; exact solves
    odd := by
      intro s hs x
      rw [fullTime] at hs
      exact (parity ⟨s,hs.1,hs.2.le⟩ x).2
    weighted := by
      refine ⟨5/4,R,Mf,by norm_num,zero_lt_one.trans_le hR,?_⟩
      intro s hs x
      rw [fullTime] at hs
      exact weighted ⟨s,hs.1,hs.2.le⟩ x
    initialRegularity := regularity (leftEndpoint ray.time_pos.le) }
  have childTilt : child.tilt = D.nextTilt := by
    change frameMatrix M n e 2 1/frameMatrix M n e 0 1 = _
    rw [entry,ratio]
  exact ⟨child,rfl,rfl,clock,matrix,cap,rfl,rfl,entry,childTilt⟩

end ChaplyginBlowup.Seed
