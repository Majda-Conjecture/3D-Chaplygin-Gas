import ChaplyginBlowup.FirstChildPreviousGradientBudget
import ChaplyginBlowup.SecondPacketPaymentAtActualScale
import ChaplyginBlowup.ClosedRayScaledActivationLabelInputs

/-! Lemma 6.1 applied to the actual second packet, keeping the same
first exact child, material labels, uncut history and forward amplitude. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

def IsSecondPacketPhysicalGeometry {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (u : Space → ℝ → Space)
    (D : PhysicalGeometryData (Metric.closedBall (0 : Space) (Real.exp (-8*z^2))))
    (F F₁ Z Z₁ : ℝ → ℝ) : Prop :=
  let X := slowParticleMap μ Φ
  let L := μ*child.target
  let S := μ*child.nextPacketStop
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  let ℓ := Real.exp (-8*z^2)
  let A := Metric.closedBall (0 : Space) ℓ
  (D.center : Space) = 0 ∧ D.t₀ = L ∧ D.S = Icc L S ∧ D.targetTime = μ*child.nextPacketTarget ∧
    D.time D.H = S ∧ D.δ = ℓ ∧ D.hchild = outerShearSize z 2 ∧
    D.a = child.coupling ∧ D.σ = Real.sqrt child.tilt ∧
    D.ε = Real.sqrt (child.coupling/outerShearSize z 1) ∧ D.y = (outerFrameScale z 2)⁻¹ ∧
    D.Θ ≤ 4*z^12 ∧
    D.M = (fun (a : A) t => slowParticleVelocityGradient μ child.flow Φ (t,a)) ∧
    D.r = (fun (a : A) t => transportedPhaseCovector X m₀ (t,a)) ∧
    D.w = (fun (a : A) t => u a t) ∧
    1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1 ∧
    PhysicalGeometryConclusion D F F₁ Z Z₁

def SecondPacketPhysicalGeometry {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (u : Space → ℝ → Space) : Prop :=
  ∃ (D : PhysicalGeometryData (Metric.closedBall (0 : Space) (Real.exp (-8*z^2)))) (F F₁ Z Z₁ : ℝ → ℝ),
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁

def SecondPacketActualForwardGeometry {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (CH : ℝ) : Prop :=
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0) n
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
    SecondPacketPhysicalGeometry child Φ u

def SecondPacketActualGeometryWithHistory {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (Cnext CH : ℝ) : Prop :=
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0) n
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  2 ≤ P ∧ SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ ∧
    ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
      (∀ a τ, τ ∈ Icc 0 L → ‖u a τ‖ ≤ P^34) ∧ SecondPacketPhysicalGeometry child Φ u

theorem SecondPacketActualGeometryWithHistory.forward_geometry
    {μ z Cnext CH : ℝ} {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (data : SecondPacketActualGeometryWithHistory child Φ Cnext CH) :
    SecondPacketActualForwardGeometry child Φ CH := by
  obtain ⟨_,_,hL,hn,ξ,u,hu,_,geometry⟩ := data
  exact ⟨hL,hn,ξ,u,hu,geometry⟩

set_option maxRecDepth 15000 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 25000000 in
theorem eventually_second_packet_actual_geometry_with_history (Cnext CH Ch : ℝ) (hNext : 0 ≤ Cnext) (hCh : 0 ≤ Ch) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ U ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
      {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
      {Rmean cost Pparent P₀ Yquarter ε X εsolver Csolver Bphys γ Cq Dq : ℝ},
    ∀ (_cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean cost Pparent P₀
      Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child),
    ∀ {Tseed Bflow seedTime absolute budget ζ : ℝ} {Φ : ℝ → Space ≃ₜ Space},
    μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → 0 < ℓ →
    ray.data.targetTime = outerSlowWidth z 0 → ray.data.Θ ≤ 4*(z^4)^2 →
    (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 1 →
    FirstChildSlowGradientOnWindow ray child →
    SolvesOn old.flow Tseed → U/μ ≤ Tseed → SeedMachEnthalpyHessianBound Tseed μ (z^4) Ch old.flow →
    FirstChildOnNextPacketWindow child (U/μ) R Bflow Cnext →
    FirstChildSecondCenterData child (U/μ) R Bflow Cnext seedTime absolute budget ζ Φ →
    FirstChildSecondForwardAmplitude child Φ CH → SecondPacketActualGeometryWithHistory child Φ Cnext CH := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_second_packet_geometry_clock,
    eventually_second_packet_geometric_payment Cnext CH Ch hNext] with z hz clock payment
  intro μ U ℓ K old child ray hμ freq R hf hR q bLin b N hb Rmean cost Pparent P₀ Yquarter ε X
    εsolver Csolver Bphys γ Cq Dq cert Tseed Bflow seedTime absolute budget ζ Φ
    mach hℓ target θ time gradient seed seedWindow hessian window center amplitude
  let Xs := slowParticleMap μ Φ
  let L := μ*child.target
  let S := μ*child.nextPacketStop
  let T := μ*child.nextPacketTarget
  let J := Icc L S
  let a := child.coupling
  let β := child.tilt
  let A := outerShearSize z 1
  let η := Real.sqrt (a/A)
  let x := outerFrameScale z 2
  let Θ := 4*z^12
  let r₀ := Real.exp (-8*z^2)
  let Λ := Metric.closedBall (0 : Space) r₀
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  let Emax := (outerLayerFrequency z 0)^(-(1/4):ℝ)
  let d := Emax+r₀*P^36/η
  let G := (96+(Ch+1))*outerShearSize z 0
  let B (t : ℝ) := μ⁻¹ • fderiv ℝ (old.flow.v (t/μ)) 0
  let B₁ (t : ℝ) := -(slowPressureSpatialHessian μ old.flow (t,0)+(B t).comp (B t))
  let p (t : ℝ) := unit (ray.data.r ray.data.center t)
  let qdir (t : ℝ) := unit (ray.data.w ray.data.center t)
  let h := ray.centerShearHeight
  let M (y : Space) (t : ℝ) := slowParticleVelocityGradient μ child.flow Φ (t,y)
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector Xs (L,0) n
  let s₀ := ‖(velocityJacobian Xs (L,0)).adjoint n‖⁻¹
  let r (y : Space) (t : ℝ) := transportedPhaseCovector Xs m₀ (t,y)
  have hz₁ : 1 ≤ z := one_le_two.trans hz
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  have hLclock : L = outerSlowWidth z 0 := by
    change μ*child.target = _
    rw [cert.1,target]
    field_simp [hμ.ne']
  obtain ⟨ha,bPos,bSmall,ePos,eOne,xLarge,theta,scale,hTarget,before,horizon⟩ := clock hμ child
  have hTS : L+(η/a)*(x/Real.sqrt β) ≤ S := hTarget.symm.trans_le before.le
  have hShort : S ≤ L+(η/a)*(x/Real.sqrt β)+(η/a)*Θ⁻¹^60 := by rwa [← hTarget]
  obtain ⟨hP,coeff,hL,hn,ξ,u,hu,labelDiff,absoluteHistory⟩ :=
    amplitude.exists_closed_history_budgets hμ hz₁ hLclock time window center.1
  have last : L ≤ S := mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have sOld : S ≤ U := by
    change μ*child.nextPacketStop ≤ U
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp window.2.2.2.2.2.1.le
  have subOld : J ⊆ Icc L U := Icc_subset_Icc_right sOld
  have subNew : J ⊆ Icc 0 S := Icc_subset_Icc_left hL.le
  have atL : L ∈ Icc 0 S := ⟨hL.le,last⟩
  obtain ⟨atp,atq,_atB,height,coupling,tilt,E₀,oldFrame⟩ :=
    cert.previous_frame_on_activation_window hz₀ hℓ target θ gradient
  change p L = child.normal at atp
  change qdir L = child.amplitudeDirection at atq
  obtain ⟨oneG,hrate⟩ := cert.previous_gradient_budget_on_second_window hz₁ hℓ target θ gradient
    hCh seed seedWindow hessian window
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,full,_,normN,_,_,_⟩ := center.1
  have unitL : IsUnit (velocityJacobian Xs (L,0)) := (full.2.2 (0:Space) L atL).1
  have centerSplit (t : ℝ) (ht : t ∈ J) : M 0 t = B t+h t • rankOne ℝ (qdir t) (p t)+E₀ t :=
    (center.2.2.2.1 t (subNew ht)).trans (oldFrame t (subOld ht)).2.2.2.2.2.2.2.2.2.2
  have eCap (t : ℝ) (ht : t ∈ J) : ‖E₀ t‖ ≤ Emax :=
    (oldFrame t (subOld ht)).2.2.2.2.2.2.2.2.1
  have angleEq : EulerPacketCrossProduct.cross (p L) (qdir L) = n := by
    rw [atp,atq]
  have labelAt (y : Space) : ‖u y L-u 0 L‖ ≤ P^34*‖y‖ := by
    simpa only [sub_zero] using labelDiff 0 y L ⟨hL.le,le_rfl⟩
  have labelData := closed_ray_scaled_activation_label_inputs hL.le last hP ePos eOne
    (Real.exp_pos (-8*z^2)).le (Real.rpow_nonneg (Real.exp_pos _).le _) coeff B E₀ p qdir h u unitL
    (by rw [angleEq]; exact normN) centerSplit eCap labelAt
  rw [angleEq] at labelData
  obtain ⟨d₀,sPos,_sCap,rNear,uNear,Err,errSplit,errCap⟩ := labelData
  have geomSmall : (256*(1000000*neighborStabilityConstant))*(η*Θ*G^2+d)*Θ^60 ≤ 1 := by
    exact (payment hμ mach a ha).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hz₁)))
  have normP (t : ℝ) (ht : t ∈ J) : ‖p t‖ = 1 := (oldFrame t (subOld ht)).1
  have normQ (t : ℝ) (ht : t ∈ J) : ‖qdir t‖ = 1 := (oldFrame t (subOld ht)).2.1
  have orth (t : ℝ) (ht : t ∈ J) : ⟪p t,qdir t⟫_ℝ = 0 := (oldFrame t (subOld ht)).2.2.1
  have dp (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt p (rayRate (B t) (p t)) J t := ((oldFrame t (subOld ht)).2.2.2.2.1).mono subOld
  have dq (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt qdir (velocityRate (B t) (p t) (qdir t)) J t :=
    ((oldFrame t (subOld ht)).2.2.2.2.2.1).mono subOld
  have dh (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt h ((-⟪p t,B t (p t)⟫_ℝ-⟪qdir t,B t (qdir t)⟫_ℝ)*h t) J t :=
    ((oldFrame t (subOld ht)).2.2.2.2.2.2.1).mono subOld
  let c₀ : Λ := ⟨0,Metric.mem_closedBall_self (Real.exp_pos (-8*z^2)).le⟩
  have mc (y : Λ) : ContinuousOn (M y) J := fun t ht =>
    (((full.2.2 (y : Space) t (subNew ht)).2.2.2.2.1).mono subNew).continuousWithinAt
  have dr (y : Λ) (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (r y) (-((M y t).adjoint (r y t))) J t :=
    (((hu y).1 t (subNew ht)).2.1).mono subNew
  have du (y : Λ) (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (u y) (amplitudeRhs (M y t) (r y t) (u y t)) J t :=
    (((hu y).1 t (subNew ht)).2.2.1).hasDerivWithinAt
  have ru (y : Λ) : ⟪r y L,u y L⟫_ℝ = 0 := ((hu y).1 L atL).2.2.2
  have centerNorm := (hu 0).2.1 rfl
  have uQ : ⟪qdir L,u 0 L⟫_ℝ = 1 := by rw [atq,real_inner_comm]; exact centerNorm.1
  have uP : ⟪p L,u 0 L⟫_ℝ ≤ 0 := by rw [atp,real_inner_comm]; exact centerNorm.2.2
  have initialR (y : Λ) :
      3*‖r y L-s₀ • EulerPacketCrossProduct.cross (p L) (qdir L)‖/(s₀*η) ≤ d := by
    rw [angleEq]
    exact rNear y
  obtain ⟨D,dc,dM,dm,du',t₀,windowEq,targetEq,endEq,rad,peak,σ,η',x',th,a',_g,_d,small,F,F₁,Z,Z₁,concl⟩ :=
    exists_stage_geometry_with_frame_renewal_budget (S := S) (t₀ := L) (Θ := Θ) (G := G) (d := d)
      (s₀ := s₀) c₀ B B₁ (fun y t => M y t) Err p qdir h (fun y t => r y t) (fun y t => u y t) (u 0 L)
      ha.1 ePos eOne bPos bSmall xLarge theta hTS hShort oneG d₀ (Real.exp_pos z) sPos
      (Real.exp_pos (-8*z^2)).le (Real.exp_pos (z^2)).le geomSmall
      (fun t ht => (hrate t ht).1) (fun t ht => (hrate t ht).2.1) (fun t ht => (hrate t ht).2.2)
      mc errCap normP normQ orth dp dq dh errSplit coupling tilt height scale dr du ru uQ uP initialR uNear
  have atOrigin : (D.center : Space) = 0 := by
    change (D.center : Space) = (c₀ : Space)
    exact congrArg Subtype.val dc
  exact ⟨hP,coeff,hL,hn,ξ,u,hu,absoluteHistory,D,F,F₁,Z,Z₁,atOrigin,t₀,windowEq,targetEq.trans hTarget.symm,
    endEq,rad,peak,a',σ,η',x',th,dM,dm,du',small,concl⟩

theorem eventually_second_packet_actual_forward_geometry (Cnext CH Ch : ℝ) (hNext : 0 ≤ Cnext) (hCh : 0 ≤ Ch) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ U ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
      {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
      {Rmean cost Pparent P₀ Yquarter ε X εsolver Csolver Bphys γ Cq Dq : ℝ},
    ∀ (_cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean cost Pparent P₀
      Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child),
    ∀ {Tseed Bflow seedTime absolute budget ζ : ℝ} {Φ : ℝ → Space ≃ₜ Space},
    μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → 0 < ℓ →
    ray.data.targetTime = outerSlowWidth z 0 → ray.data.Θ ≤ 4*(z^4)^2 →
    (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 1 →
    FirstChildSlowGradientOnWindow ray child →
    SolvesOn old.flow Tseed → U/μ ≤ Tseed → SeedMachEnthalpyHessianBound Tseed μ (z^4) Ch old.flow →
    FirstChildOnNextPacketWindow child (U/μ) R Bflow Cnext →
    FirstChildSecondCenterData child (U/μ) R Bflow Cnext seedTime absolute budget ζ Φ →
    FirstChildSecondForwardAmplitude child Φ CH → SecondPacketActualForwardGeometry child Φ CH := by
  refine (eventually_second_packet_actual_geometry_with_history Cnext CH Ch hNext hCh).mono ?_
  intro z ready μ U ℓ K old child ray hμ freq R hf hR q bLin b N hb Rmean cost Pparent P₀ Yquarter ε X
    εsolver Csolver Bphys γ Cq Dq cert Tseed Bflow seedTime absolute budget ζ Φ
    mach hℓ target theta time gradient seed seedWindow hessian window center amplitude
  exact (ready cert mach hℓ target theta time gradient seed seedWindow hessian window center amplitude).forward_geometry

end ChaplyginBlowup.Seed
