import ChaplyginBlowup.SecondPacketExactCenterOnRay
import ChaplyginBlowup.ClosedSlabMaterialPhase
import ChaplyginBlowup.RayPhysicalNextFrame

/-! The previous packet's normalized ray, amplitude, and physical
height form the moving frame on the next slow time window. Its matrix
satisfies the Riccati equation of that very same parent flow. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary EulerPacketMovingFrame
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem OuterCenterParticleFlow.center_on_slow_clock
    {μ T : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (flow : OuterCenterParticleFlow μ T f Φ) (hμ : 0 < μ) (hT : 0 < T) (m₀ : Space) :
    let I := Icc (0:ℝ) (μ*T)
    let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (f.v (τ/μ)) 0
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    ∀ τ ∈ I, slowParticleVelocityGradient μ f Φ (τ,0) = B τ ∧
      transportedPhaseCovector (slowParticleMap μ Φ) m₀ (τ,0) =
        (velocityJacobian Y (τ/μ,0)).adjoint m₀ ∧
      HasDerivWithinAt B (-(slowPressureSpatialHessian μ f (τ,0)+(B τ).comp (B τ))) I τ := by
  intro I B Y
  have phys {s : ℝ} (hs : s ∈ I) : s/μ ∈ Icc 0 T :=
    ⟨div_nonneg hs.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using hs.2)⟩
  have atCenter {s : ℝ} (hs : s ∈ I) : slowParticleVelocityGradient μ f Φ (s,0) = B s := by
    rw [slowParticleVelocityGradient_eq_scaled,flow.origin _ (phys hs)]
    rfl
  obtain ⟨_,_,_,_,cov,_,_⟩ := flow.toClosedSlabFlowRegularity.material_phase_on_closed_slab Φ hT
    flow.forward flow.inverse m₀
  intro τ ht
  let t : Icc (0:ℝ) T := ⟨τ/μ,phys ht⟩
  have read := cov t 0
  change (velocityJacobian Y (t,Φ t 0)).adjoint m₀ =
    transportedPhaseCovector (fun w : SpaceTime => Φ w.1 w.2) m₀ (t,0) at read
  rw [flow.origin t t.property] at read
  have rate := (flow.rates.2.2 (0:Space) τ ht).2.2.2.2.1
  change HasDerivWithinAt (fun s => slowParticleVelocityGradient μ f Φ (s,0))
    (-(slowPressureSpatialHessian μ f (τ,Φ (τ/μ) 0)+
    (slowParticleVelocityGradient μ f Φ (τ,0)).comp (slowParticleVelocityGradient μ f Φ (τ,0)))) I τ at rate
  rw [flow.origin _ (phys ht),atCenter ht] at rate
  exact ⟨atCenter ht,read.symm,rate.congr_of_mem (fun _ hs => (atCenter hs).symm) ht⟩

/-- The frame and the center perturbation on the entire new window. The
matrix and its derivative are the measured velocity gradient and pressure
Hessian of the preceding parent. -/
def OuterPreviousFrameOnClosedWindow {μ z : ℝ} {n : ℕ} (first : ExactOuterLayer μ z n)
    (next : ExactOuterLayer μ z (n+1)) : Prop :=
  let L := μ*next.target
  let J := Icc L (μ*next.nextPacketStop)
  let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0
  let B₁ (τ : ℝ) := -(slowPressureSpatialHessian μ first.flow (τ,0)+(B τ).comp (B τ))
  ∃ (p q : ℝ → Space) (h : ℝ → ℝ) (E : ℝ → Space →L[ℝ] Space),
    p L = next.normal ∧ q L = next.amplitudeDirection ∧ B L = next.parentGradient ∧
    h L = outerShearSize z (n+1) ∧
    ⟪p L,B L (q L)⟫_ℝ = next.coupling ∧
    ⟪EulerPacketCrossProduct.cross (p L) (q L),B L (q L)⟫_ℝ = next.coupling*next.tilt ∧
    ∀ τ ∈ J, ‖p τ‖ = 1 ∧ ‖q τ‖ = 1 ∧ ⟪p τ,q τ⟫_ℝ = 0 ∧ 0 < h τ ∧
      HasDerivWithinAt p (rayRate (B τ) (p τ)) J τ ∧
      HasDerivWithinAt q (velocityRate (B τ) (p τ) (q τ)) J τ ∧
      HasDerivWithinAt h ((-⟪p τ,B τ (p τ)⟫_ℝ-⟪q τ,B τ (q τ)⟫_ℝ)*h τ) J τ ∧
      HasDerivWithinAt B (B₁ τ) J τ ∧
      ‖E τ‖ ≤ (outerLayerFrequency z n)^(-(1/4):ℝ) ∧
      spatialMatrixFrobeniusNorm (E τ) ≤ (outerLayerFrequency z n)^(-(1/4):ℝ) ∧
      μ⁻¹ • fderiv ℝ (next.flow.v (τ/μ)) 0 = B τ+h τ • rankOne ℝ (q τ) (p τ)+E τ

set_option maxHeartbeats 8500000 in
theorem SecondPacketExactCenterOnRay.next_window_frame
    {μ z R Bflow Cnext Bprev cost : ℝ} {k : ℕ} {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2}
    {Φnew : ℝ → Space ≃ₜ Space} (center : SecondPacketExactCenterOnRay first next)
    (hμ : 0 < μ) (step : ExactOuterLayerUpdate k Bprev cost first next)
    (window : OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φnew) :
    OuterPreviousFrameOnClosedWindow first next := by
  unfold OuterPreviousFrameOnClosedWindow
  intro L J B B₁
  obtain ⟨Φ,_,particles,_,_,_,_,u,D,F,F₁,W,W₁,_,geometry,t,tNext,pNext,qNext,_,_,_,E,shear⟩ := center
  obtain ⟨origin,_,_,target,horizon,radius,ampSize,_,_,_,_,_,matrix,ray,velocity,_,concl⟩ := geometry
  let U := first.nextPacketStop
  let I := Icc (0:ℝ) U
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*first.target,0)
    (EulerPacketCrossProduct.cross first.normal first.amplitudeDirection)
  let m (s : I) := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (s,0)).adjoint m₀
  let A := outerShearSize z 2
  let ν := Real.exp (-8*z^2)
  let p (τ : ℝ) := unit (D.r D.center τ)
  let q (τ : ℝ) := unit (D.w D.center τ)
  let h := primaryShear (A/D.targetSize) (D.r D.center) (D.w D.center)
  have hU : 0 < U := window.target_pos.trans (window.advance.trans (window.target_before_stop.trans window.stop_inside))
  have hL : 0 ≤ L := (mul_pos hμ window.target_pos).le
  have Sstop := mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le
  have sub : J ⊆ Icc (0:ℝ) (μ*U) := Icc_subset_Icc hL Sstop
  have targetEq : D.targetTime = L := target.trans (congrArg (μ*·) step.nextTarget.symm)
  have interval : J ⊆ Icc D.targetTime (D.time D.H) := by rw [targetEq,horizon]; exact Icc_subset_Icc_right Sstop
  have read := particles.center_on_slow_clock hμ hU m₀
  have physical (s : I) : D.M D.center (μ*s) = B (μ*s) ∧
      D.r D.center (μ*s) = m s ∧ D.w D.center (μ*s) = u 0 (μ*s) := by
    have atS := read (μ*s) ⟨mul_nonneg hμ.le s.property.1,mul_le_mul_of_nonneg_left s.property.2 hμ.le⟩
    have mat : D.M D.center (μ*s) = slowParticleVelocityGradient μ first.flow Φ (μ*s,0) := by
      rw [matrix]; change slowParticleVelocityGradient μ first.flow Φ (μ*s,(D.center:Space)) = _; rw [origin]
    refine ⟨mat.trans atS.1,?_,?_⟩
    · rw [ray]
      change transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*s,(D.center:Space)) = _
      rw [origin,atS.2.1,mul_div_cancel_left₀ _ hμ.ne']
    · rw [velocity]; change u (D.center:Space) (μ*s) = _; rw [origin]
  have ht : μ*(t:ℝ) = L := congrArg (μ*·) tNext
  have atP : p L = next.normal := by rw [← ht]; exact (congrArg unit (physical t).2.1).trans pNext.symm
  have atQ : q L = next.amplitudeDirection := by rw [← ht]; exact (congrArg unit (physical t).2.2).trans qNext.symm
  have atB : B L = next.parentGradient := by
    change μ⁻¹ • fderiv ℝ (first.flow.v ((μ*next.target)/μ)) 0 = _
    rw [mul_div_cancel_left₀ _ hμ.ne',step.parentAtTarget]
  have tilt : ⟪EulerPacketCrossProduct.cross next.normal next.amplitudeDirection,
        next.parentGradient next.amplitudeDirection⟫_ℝ = next.coupling*next.tilt := by
    have pos : 0 < next.coupling := (by norm_num : (0:ℝ) < 1/2).trans_le next.couplingRange.1
    change _ = next.coupling*(⟪EulerPacketCrossProduct.cross next.normal next.amplitudeDirection,
      next.parentGradient next.amplitudeDirection⟫_ℝ/next.coupling)
    field_simp [pos.ne']
  have coef : D.amplitude/ν = A/D.targetSize := (div_eq_div_iff (Real.exp_pos _).ne' concl.target_positive.ne').mpr
    (by rw [concl.amplitude_normalization,radius,ampSize]; exact mul_comm _ _)
  have height (s : I) : h (μ*s) = D.amplitude*(‖m s‖*‖u 0 (μ*s)‖)/ν := by
    change (A/D.targetSize)*(‖D.r D.center (μ*s)‖*‖D.w D.center (μ*s)‖) = _
    rw [← coef,(physical s).2.1,(physical s).2.2]
    ring
  have ⟨hTarget,frame,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval concl (A := A) (Real.exp_pos _)
  let atTime (τ : ℝ) := projIcc (0:ℝ) U hU.le (τ/μ)
  refine ⟨p,q,h,fun τ => E (atTime τ),atP,atQ,atB,targetEq ▸ hTarget,?_,?_,?_⟩
  · rw [atP,atQ,atB]; rfl
  · rwa [atP,atQ,atB]
  intro τ hτ
  have τold := sub hτ
  have htphys : τ/μ ∈ I := ⟨div_nonneg τold.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using τold.2)⟩
  let s : I := ⟨τ/μ,htphys⟩
  have slow : μ*(s:ℝ) = τ := by dsimp only [s]; field_simp [hμ.ne']
  have readS := physical s
  rw [slow] at readS
  obtain ⟨oneP,oneQ,orth,positive,dp,dq,dh⟩ := frame τ (interval hτ)
  rw [readS.1] at dp dq dh
  have dh' := (dh.mono interval).congr_deriv (by ring :
    -(⟪p τ,B τ (p τ)⟫_ℝ+⟪q τ,B τ (q τ)⟫_ℝ)*h τ = (-⟪p τ,B τ (p τ)⟫_ℝ-⟪q τ,B τ (q τ)⟫_ℝ)*h τ)
  have hRate := (read τ τold).2.2.mono sub
  have chosen : atTime τ = s := projIcc_of_mem hU.le htphys
  simp only [chosen]
  obtain ⟨error,frob,split⟩ := shear s
  refine ⟨oneP,oneQ,orth,positive,dp.mono interval,dq.mono interval,dh',hRate,error,frob,?_⟩
  have heightS := height s
  rw [slow] at heightS
  change _ = B τ+h τ • (innerSL ℝ (unit (D.r D.center τ))).smulRight (unit (D.w D.center τ))+E s
  rw [heightS,readS.2.1,readS.2.2]
  change μ⁻¹ • fderiv ℝ (next.flow.v s) 0 = μ⁻¹ • fderiv ℝ (first.flow.v s) 0+
    (D.amplitude*(‖m s‖*‖u 0 (μ*s)‖)/ν) • (innerSL ℝ (unit (m s))).smulRight (unit (u 0 (μ*s)))+E s at split
  rw [slow] at split
  exact split

end ChaplyginBlowup.Seed
