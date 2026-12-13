import ChaplyginBlowup.OuterPreviousFrameOnClosedWindow
import ChaplyginBlowup.OuterPositivePacketGeometryPayment
import ChaplyginBlowup.OuterPacketCutoffOnMaterialPhase

/-! The actual material ray and amplitude enter the moving-frame
comparison on the prescribed support and time window of a positive packet. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay
open scoped RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Physical data of the forward comparison on a specified parent. Its
velocity gradient, ray, and uncut amplitude are identified on every label,
and the normalization is the one in the material leading amplitude. -/
structure IsOuterPacketForwardGeometry {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1))
    (Φ : ℝ → Space ≃ₜ Space) (u : Space → ℝ → Space)
    (D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))))
    (F F₁ Z Z₁ : ℝ → ℝ) : Prop where
  center : (D.center:Space) = 0
  activation : D.t₀ = μ*parent.target
  interval : D.S = Icc (μ*parent.target) (μ*parent.nextPacketStop)
  target : D.targetTime = μ*parent.nextPacketTarget
  stop : D.time D.H = μ*parent.nextPacketStop
  cutoff : D.δ = Real.exp (-8*outerFastScale z (n+1))
  height : D.hchild = outerShearSize z (n+2)
  coupling : D.a = parent.coupling
  angle : D.σ = Real.sqrt parent.tilt
  epsilon : D.ε = Real.sqrt (parent.coupling/outerShearSize z (n+1))
  target_scale : D.y = (outerFrameScale z (n+2))⁻¹
  horizon : D.Θ ≤ 4*(outerFastScale z n)^12
  gradient : D.M = fun (a : Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))) t =>
    slowParticleVelocityGradient μ parent.flow Φ (t,a)
  ray : let X := slowParticleMap μ Φ
    let m₀ := particleFlowActivationCovector X (μ*parent.target,0)
      (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
    D.r = fun (a : Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))) t =>
      transportedPhaseCovector X m₀ (t,a)
  amplitude : D.w = fun (a : Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))) t => u a t
  error : 1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1
  comparison : PhysicalGeometryConclusion D F F₁ Z Z₁
  normalization : let t := parent.nextPacketTarget
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
      (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
    let m := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (t,0)).adjoint m₀
    D.amplitude = Real.exp (-8*outerFastScale z (n+1))*outerShearSize z (n+2)/(‖m‖*‖u 0 (μ*t)‖)

/-- One choice of amplitude has its transverse variational history, the
material phase and cutoff, and the forward comparison at the actual target. -/
def OuterPacketForwardGeometry {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1))
    (Φ : ℝ → Space ≃ₜ Space) (Cnext CH : ℝ) : Prop :=
  let L := μ*parent.target
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
    (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
  let P := outerPacketHistoryLabelCost μ z Cnext CH (n+1)
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsOuterPacketAmplitudeFamily parent Φ CH hL m₀ hn ξ u ∧ 2 ≤ P ∧
    SlowRayLabelCoefficientBounds μ parent.nextPacketStop P parent.flow Φ ∧ ‖ξ‖ ≤ P ∧
    (∀ a t, t ∈ Icc 0 L → ‖u a t‖ ≤ P^34) ∧
    (∀ a b t, t ∈ Icc 0 L → ‖u b t-u a t‖ ≤ P^34*‖b-a‖) ∧
    IsOuterPacketPhysicalWave parent Φ m₀ u ∧
    ∃ D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))),
      ∃ F F₁ Z Z₁, IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁

set_option maxHeartbeats 16000000 in
theorem eventually_outer_material_packet_forward_geometry {Dmach Cnext : ℝ}
    (hMach : 0 < Dmach) (hNext : 0 ≤ Cnext) (CH G₀ : ℝ) (oneG₀ : 1 ≤ G₀) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/Dmach))^(1/4:ℝ)
      ∀ (j : ℕ) {q : ℕ} {K cost R Bflow seedTime absolute : ℝ}
        {first : ExactOuterLayer μ z (j+1)} {next : ExactOuterLayer μ z (j+2)} {Φ : ℝ → Space ≃ₜ Space},
        ExactOuterLayerUpdate q K cost first next →
        OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φ →
        OuterPreviousFrameOnClosedWindow first next →
        OuterPacketPositiveRayHistory next seedTime absolute Φ → OuterPacketMaterialAmplitude next Φ Cnext CH →
        let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0
        let G := G₀*outerShearSize z (j+1)
        (∀ τ ∈ Icc (μ*next.target) (μ*next.nextPacketStop), ‖B τ‖ ≤ G ∧
          ‖-(slowPressureSpatialHessian μ first.flow (τ,0)+(B τ).comp (B τ))‖ ≤ G^2) →
        OuterPacketForwardGeometry next Φ Cnext CH := by
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (1:ℝ)),
    fast.eventually eventually_outer_positive_packet_geometry_clock,
    eventually_outer_positive_packet_geometry_payment hMach hNext CH G₀] with μ hμ₀ hz clock payment
  intro z j q K cost R Bflow seedTime absolute first next Φ step window frame history material B G budget
  have hμ : 0 < μ := hμ₀
  let n := j+1
  let v := outerFastScale z n
  let ℓ := Real.exp (-8*outerFastScale z (n+1))
  let Λ := Metric.closedBall (0:Space) ℓ
  let L := μ*next.target
  let S := μ*next.nextPacketStop
  let J := Icc L S
  let X := slowParticleMap μ Φ
  let normal := EulerPacketCrossProduct.cross next.normal next.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) normal
  let M (a : Space) (t : ℝ) := slowParticleVelocityGradient μ next.flow Φ (t,a)
  let r (a : Space) (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
  let s₀ := ‖(velocityJacobian X (L,0)).adjoint normal‖⁻¹
  let B₁ (τ : ℝ) := -(slowPressureSpatialHessian μ first.flow (τ,0)+(B τ).comp (B τ))
  let a := next.coupling
  let β := next.tilt
  let ε := Real.sqrt (a/outerShearSize z (n+1))
  let x := outerFrameScale z (n+2)
  let Θ := 4*v^12
  let Emax := (outerLayerFrequency z n)^(-(1/4):ℝ)
  let P := outerPacketHistoryLabelCost μ z Cnext CH (n+1)
  let d := Emax+ℓ*P^36/ε
  obtain ⟨hL,hn,ξ,u,family,two,coeff,coord,historySize,label,wave⟩ := material
  obtain ⟨p,qdir,h,E,atP,atQ,_,height,coupling,tilt,old⟩ := frame
  obtain ⟨ha,bPos,bSmall,ePos,eOne,xLarge,theta,scale,hTarget,before,short⟩ := clock n hμ next
  have last : L ≤ S := mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le
  have subNew : J ⊆ Icc 0 S := Icc_subset_Icc_left hL.le
  have onL : L ∈ Icc 0 S := ⟨hL.le,last⟩
  have center := window.center_on_physical_particles hμ step
  have split (τ : ℝ) (ht : τ ∈ J) : M 0 τ = B τ+h τ • rankOne ℝ (qdir τ) (p τ)+E τ :=
    (center.2 τ (subNew ht)).trans (old τ ht).2.2.2.2.2.2.2.2.2.2
  have eCap (τ : ℝ) (ht : τ ∈ J) : ‖E τ‖ ≤ Emax := (old τ ht).2.2.2.2.2.2.2.2.1
  have angleEq : EulerPacketCrossProduct.cross (p L) (qdir L) = normal := by rw [atP,atQ]
  have unitL := (history.2.1.2.2 (0:Space) L onL).1
  have labelAt (y : Space) : ‖u y L-u 0 L‖ ≤ P^34*‖y‖ := by
    simpa only [sub_zero] using label 0 y L ⟨hL.le,le_rfl⟩
  have measured := closed_ray_scaled_activation_label_inputs (ℓ := ℓ) (Emax := Emax) hL.le last two ePos eOne (Real.exp_nonneg _)
    (Real.rpow_nonneg (Real.exp_nonneg _) _) coeff B E p qdir h u unitL
    (by rw [angleEq]; exact history.2.2.2.1) split eCap labelAt
  rw [angleEq] at measured
  obtain ⟨dPos,sPos,_,rayNear,ampNear,Err,splitAll,errCap⟩ := measured
  have upper := payment j a ha
  have oneScale : 1 ≤ outerFrameScale z (n+1) := one_le_pow₀ (hz.trans (initial_scale_le_outerFastScale hz n))
  have small := upper.trans (inv_le_one_of_one_le₀ (one_le_pow₀ oneScale))
  have oneG : 1 ≤ G := one_le_mul_of_one_le_of_one_le oneG₀
    (Real.one_le_exp (zero_le_one.trans (hz.trans (initial_scale_le_outerFastScale hz j))))
  let base : Λ := ⟨0,Metric.mem_closedBall_self (Real.exp_nonneg _)⟩
  have mc (y : Λ) : ContinuousOn (M y) J := fun τ ht =>
    (((history.2.1.2.2 (y:Space) τ (subNew ht)).2.2.2.2.1).mono subNew).continuousWithinAt
  have initialR (y : Λ) : 3*‖r y L-s₀ • EulerPacketCrossProduct.cross (p L) (qdir L)‖/(s₀*ε) ≤ d := by
    rw [angleEq]; exact rayNear y
  have uQ : ⟪qdir L,u 0 L⟫_ℝ = 1 := by rw [atQ,real_inner_comm]; exact family.center_tangent
  have uP : ⟪p L,u 0 L⟫_ℝ ≤ 0 := by rw [atP,real_inner_comm]; exact family.center_upper
  obtain ⟨D,dc,dM,dm,du,atL,domain,targetEq,endEq,rad,peak,σ,η,xscale,th,measuredA,_,_,error,F,F₁,Z,Z₁,concl⟩ :=
    exists_stage_geometry_with_frame_renewal_budget (S := S) (t₀ := L) (Θ := Θ) (G := G) (d := d)
      (ν := ℓ) (A := outerShearSize z (n+2))
      (s₀ := s₀) base B B₁ (fun y τ => M y τ) Err p qdir h (fun y τ => r y τ) (fun y τ => u y τ) (u 0 L)
      ha.1 ePos eOne bPos bSmall xLarge theta (hTarget.symm.trans_le before.le) (by rwa [← hTarget])
      oneG dPos (Real.exp_pos _) sPos (Real.exp_nonneg _) (Real.exp_nonneg _) small
      (fun τ ht => (old τ ht).2.2.2.2.2.2.2.1) (fun τ ht => (budget τ ht).1) (fun τ ht => (budget τ ht).2)
      mc errCap (fun τ ht => (old τ ht).1) (fun τ ht => (old τ ht).2.1) (fun τ ht => (old τ ht).2.2.1)
      (fun τ ht => (old τ ht).2.2.2.2.1) (fun τ ht => (old τ ht).2.2.2.2.2.1)
      (fun τ ht => (old τ ht).2.2.2.2.2.2.1) splitAll coupling tilt height scale
      (fun y τ ht => (((family.path y).1 τ (subNew ht)).2.1).mono subNew)
      (fun y τ ht => (((family.path y).1 τ (subNew ht)).2.2.1).hasDerivWithinAt)
      (fun y => ((family.path y).1 L onL).2.2.2) uQ uP initialR ampNear
  have origin : (D.center:Space) = 0 := congrArg Subtype.val dc
  have target : D.targetTime = μ*next.nextPacketTarget := targetEq.trans hTarget.symm
  refine ⟨hL,hn,ξ,u,family,two,coeff,coord,historySize,label,wave,D,F,F₁,Z,Z₁,
    origin,atL,domain,target,endEq,rad,peak,measuredA,σ,η,xscale,th,dM,dm,du,error,concl,?_⟩
  let t := next.nextPacketTarget
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let b := (velocityJacobian Y (t,0)).adjoint m₀
  let st : Icc (0:ℝ) next.nextPacketStop := ⟨t,(window.target_pos.trans window.advance).le,window.target_before_stop.le⟩
  have atCov := ((wave.1.2.2.2.2 st 0).2.2.2)
  rw [(center.1 t st.property).1] at atCov
  have size : D.targetSize = ‖b‖*‖u 0 (μ*t)‖ := by
    change ‖D.r D.center D.targetTime‖*‖D.w D.center D.targetTime‖ = _
    rw [dm,du,target]
    change ‖r (D.center:Space) (μ*t)‖*‖u (D.center:Space) (μ*t)‖ = _
    rw [origin]; exact congrArg (fun v : Space => ‖v‖*‖u 0 (μ*t)‖) atCov.symm
  change D.amplitude = ℓ*outerShearSize z (n+2)/(‖b‖*‖u 0 (μ*t)‖)
  rw [← size]
  exact (eq_div_iff concl.target_positive.ne').mpr (concl.amplitude_normalization.trans (by rw [rad,peak]))

end ChaplyginBlowup.Seed
