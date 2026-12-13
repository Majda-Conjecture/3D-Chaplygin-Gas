import ChaplyginBlowup.ActualThirdPacketForwardGeometry
import ChaplyginBlowup.ScheduledPacketPhysicalNewtonGraphs
import ChaplyginBlowup.SecondPacketNewtonGraphs
import ChaplyginBlowup.SecondPacketCompletedPrefixAtPhysicalScale
import ChaplyginBlowup.SecondPacketScheduledTrialState
import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.OuterMachQuarterFrequency

/-! The finite means and oscillations of the third packet on the very second
Newton solution carrying its ray, with the literal trial state at the
prescribed frequency of §6.5. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev DerivativeWeight

/-- All levels of one finite hierarchy, the measured second pressure component
and the bounds of the actual finite sum on both faces of the physical slab.
At a prescribed Newton order the state and source graphs use this same sum.
A further conclusion can depend on its precise mean radius and finite field. -/
def OuterPacketFinitePrefix {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1))
    (hT : 0 < parent.nextPacketStop) (Φ : ℝ → Space ≃ₜ Space) (m₀ : Space) (u : Space → ℝ → Space)
    (D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))))
    (Z : ℝ → ℝ) (Rold Ecap : ℝ) (N : ℕ) (newtonOrder : Option {b : ℕ // 6 ≤ b} := none)
    (onTrial : Option (ℝ → (SpaceTime → SoundState) → Prop) := none) : Prop :=
  let T := parent.nextPacketStop
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let fastScale := outerFastScale z (n+1)
  let ℓ := Real.exp (-8*fastScale)
  let freq := outerLayerFrequency z (n+1)
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
  let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
  let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
  let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
  let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
  ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun w : SpaceTime => (parent.flow.ρ w.1 w.2)⁻¹) (Function.uncurry parent.flow.v))
    (Ψ : ℝ → Space ≃ₜ Space) (g : Trace T ℝ) (Rmean Ucost Ugrad : ℝ),
    EqOn Ψ Φ I ∧ Rold ≤ Rmean ∧ Rmean ≤ max Rold (Real.exp (45*Ecap*fastScale)) ∧
    1 ≤ Ugrad ∧ Ugrad ≤ Ucost ∧ Ucost ≤ Ecap*fastScale ∧ Peak ≤ Real.exp Ucost ∧
    (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)) ∧
      0 < g t ∧ D.amplitude*g t ≤ Peak ∧ ((t:ℝ) ≤ parent.target → g t = 1)) ∧
    let X (w : SpaceTime) := Ψ w.1 w.2
    let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
    let amp (t : I) := D.amplitude*g t
    ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
      (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ S ×ˢ (univ : Set ℝ),
        P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
          soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
          (coeff.C (t,x)*‖normal (t,x)‖^2))*Angle.normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
      P.CommonCostBound Ucost Ugrad ∧
      let trial (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph freq φ w))
      let state := ∀ w ∈ S, (1/2:ℝ)+1/64 ≤ (trial w).snd ∧ (trial w).snd ≤ 2-1/64 ∧
        ‖(trial w).fst‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*(trial w).snd
      let checked := match newtonOrder with
        | none => state
        | some order => state ∧ ∀ Rcorr, Rmean ≤ Rcorr →
            ScheduledPacketPhysicalNewtonGraphs hT freq Rcorr order.val order.property N old φ (fun i w => P.mean i w.1+P.oscillation i w)
      match onTrial with
      | none => checked
      | some conclusion => checked ∧ conclusion Rmean trial

set_option maxRecDepth 18000 in
set_option maxHeartbeats 42000000 in
/-- For each prescribed finite third truncation, the seed, the first two
exact solutions and the complete third prefix use the same Mach number.
The truncation, its cost and the requested Newton order precede the
small-Mach neighbourhood. The graphs then exist at every larger weight radius. -/
theorem exists_actual_third_packet_finite_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (newtonOrder : Option {b : ℕ // 6 ≤ b} := none) (keepSeedState : Bool := false) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ Cflow : ℝ) (N₂ : ℕ),
      ∀ N : ℕ, 2 ≤ N → ∀ degree : ℕ, 101 ≤ degree → ∃ Ecap : ℝ, 0 < Ecap ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/((s+11+s/η)*L))
      let z := X^(1/4:ℝ)
      let seedTime : ℝ := 6*X^(-(498:ℝ))
      let CH₂ := CH+outerPacketHessianCost
      let absolute := CH₂*outerShearSize z 1*outerShearSize z 2
      let ζ := (16*(outerPacketHistoryActionCost CH₂+1))⁻¹
      let f₂ := outerLayerFrequency z 1
      let Bflow := Cflow*(1+Real.log f₂)
      let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z₀ : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z₀ first.nextPacketStop (5/4) R (f₂^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space)
        (window : OuterParentOnNextWindow next first.nextPacketStop R Bflow packetNextParentDerivativeCost Φ)
        (bounds : ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R),
        0 < μ ∧ seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
        μ*first.nextPacketStop ≤ seedTime ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
        ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
        OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
        OuterPacketPositiveRayHistory next seedTime absolute Φ ∧ OuterPacketPhysicalSupportRadius next Φ ∧
        FirstChildSecondCenterData (positivePacketParent next) first.nextPacketStop R Bflow packetNextParentDerivativeCost
          seedTime absolute 1 ζ Φ (bounds.scheduledActivation step.nextTarget) ∧
        let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*next.target,0)
          (EulerPacketCrossProduct.cross next.normal next.amplitudeDirection)
        ∃ (hL : 0 < μ*next.target) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
          IsOuterPacketAmplitudeFamily next Φ CH₂ hL m₀ hn ξ u ∧ IsOuterPacketPhysicalWave next Φ m₀ u ∧
          OuterMaterialPacketTargetFrame next Φ u ∧
          ∃ (D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z 2))))
            (F F₁ Z Z₁ : ℝ → ℝ), IsOuterPacketForwardGeometry next Φ u D F F₁ Z Z₁ ∧
            OuterPacketRelativeSize D (outerFrameScale z 2) (outerPacketHistoryLabelCost μ z packetNextParentDerivativeCost CH₂ 2) ∧
            OuterPacketFinitePrefix next window.solves.positiveTime Φ m₀ u D Z R Ecap N newtonOrder := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ :=
    exists_actual_third_packet_forward_geometry_on_seed_clock basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ true (keepSeedState := keepSeedState)
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cflow,N₂,build⟩ := choose q₂ hq₂
  refine ⟨Dq₂,Cflow,N₂,?_⟩
  intro N hN degree hDegree
  let CH₂ := CH+outerPacketHessianCost
  let ζ := (16*(outerPacketHistoryActionCost CH₂+1))⁻¹
  have hζ : 0 < ζ := inv_pos.mpr (mul_pos (by norm_num)
    (by linarith only [one_le_outerPacketHistoryActionCost CH₂]))
  let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have hState : 0 ≤ Cstate := by dsimp only [Cstate]; positivity
  have hRm : 0 < s+11+s/η := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have localScale := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).comp fast
  obtain ⟨Ecap,hEcap,prepare⟩ := exists_second_packet_completed_prefix_at_physical_scale basis bLin hLin N hN
    degree hDegree (max Cflow 0) packetNextParentDerivativeCost (positivePacketProfileHessianCost CH₂)
    (le_max_right _ _) packetNextParentDerivativeCost_pos.le
  refine ⟨Ecap,hEcap,?_⟩
  let order := newtonOrder.getD ⟨6,le_rfl⟩
  have newton := eventually_second_packet_physical_newton_graphs_and_residual_caps order.val order.property
    N hN packetNextParentDerivativeCost Ecap packetNextParentDerivativeCost_pos.le hEcap.le
  filter_upwards [build,self_mem_nhdsWithin,localScale.eventually prepare,localScale.eventually newton,
    localScale.eventually (eventually_first_child_activation_scales hζ),
    localScale.eventually (eventually_ge_atTop (4*Cstate*Ecap)),
    eventually_outer_quarter_frequency_pays_mach_inverse hMach zero_lt_one,
    eventually_second_packet_activation_remainder_at_mach hMach hζ (64*Real.exp 6+3)]
    with μ chosen positive make graphs scales large quarter signed
  intro X z seedTime CHnext absolute tolerance f₂ Bflow cost
  obtain ⟨seed,first,next,R,Z₀,correction,step,Φ,hseed,initial,oldGrad,same,target,grad,anti,
    window,_,ray,curvature,velocity,physical,history,_,support,clock,parent,geometry⟩ := chosen
  obtain ⟨hτ,hn,ξ,u,family,_,_,_,size,_,wave,frame,D,F,F₁,Z,Z₁,geom,early⟩ := geometry
  have hμ : 0 < μ := positive
  let v := outerFastScale z 1
  have oneV : 1 ≤ v := (by norm_num : (1:ℝ) ≤ 3).trans scales.1
  have center := parent.center_on_next_window hμ scales step window curvature.history history (signed step ray)
  have stopClock := (mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le).trans clock
  have time : next.nextPacketStop ≤ μ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using stopClock.trans parent.seed_time_le_one)
  have activation := (mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le).trans stopClock
  have flowCost : Bflow ≤ max Cflow 0*(1+v^2) := outer_packet_flow_cost_le_square Cflow oneV
  have hAbs : 0 ≤ μ^2*absolute := mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (add_nonneg hCH outerPacketHessianCost_pos.le) (Real.exp_nonneg _)) (Real.exp_nonneg _))
  have radial0 : 0 ≤ 3*(cap:ℝ)+δ*μ^2 := add_nonneg (mul_nonneg (by norm_num) cap.property.1.le)
    (mul_nonneg hδ.le (sq_nonneg _))
  have parity (t : ℝ) (ht : t ∈ Icc (0:ℝ) next.nextPacketStop) (x : Space) :
      next.flow.ρ t (-x) = next.flow.ρ t x ∧ next.flow.v t (-x) = -next.flow.v t x := by
    rw [same]
    exact correction.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
  obtain ⟨Bg⟩ := window.background.joint
  have rep (t : Icc (0:ℝ) next.nextPacketStop) : (Bg.value [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => flowSoundField next.flow (t,x) := by simpa only [sub_zero] using Bg.represents t
  have past : ∀ t ∈ Icc 0 (μ*next.target), ‖u 0 t‖ ≤
      (secondPacketHistoryLabelCap μ v packetNextParentDerivativeCost (positivePacketProfileHessianCost CH₂))^34 := by
    rw [show v = outerFastScale z 1 from rfl,positive_packet_profile_label_cost]
    exact size 0
  have ds : D.s₀⁻¹ ≤ 2*secondPacketHistoryLabelCap μ v packetNextParentDerivativeCost
      (positivePacketProfileHessianCost CH₂) := by
    rw [show v = outerFastScale z 1 from rfl,positive_packet_profile_label_cost]
    exact early.1
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common⟩ :=
    make hμ parent.mach_le_one (quarter 1).1 window.positive_packet_window center physical
      (by norm_num) hAbs radial0 parent.radial.density (parent.radial.inverses.trans (min_le_left _ _))
      parent.radius_ge_one activation le_rfl (congrArg (μ*·) target) time flowCost parity parent.radial.radial
      Bg.value Bg.valueSpatial rep window.background.sound.some window.background.velocity.some
      family.positive_profile_history past geom.positive_profile_geometry ds
  have stateGate : 4*Cstate*Ucost ≤ Real.log (outerLayerFrequency v 1) := by
    rw [log_second_packet_frequency_eq (zero_le_one.trans oneV)]
    calc
      _ ≤ (4*Cstate)*(Ecap*v^2) := mul_le_mul_of_nonneg_left price (mul_nonneg (by norm_num) hState)
      _ = (4*Cstate*Ecap)*v^2 := by ring
      _ ≤ v*v^2 := mul_le_mul_of_nonneg_right large (sq_nonneg _)
      _ = _ := by ring
  have amp (t : Icc (0:ℝ) next.nextPacketStop) :=
    And.intro (mul_pos early.2.2.2.2.1 (gRead t).2.1) (gRead t).2.2.1
  have hPeak := (amp ⟨0,le_rfl,window.solves.positiveTime.le⟩).1.le.trans (amp _).2
  let ℓ := Real.exp (-8*outerFastScale z 2)
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*next.target,0)
    (EulerPacketCrossProduct.cross next.normal next.amplitudeDirection)
  let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
  let trialState (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N,
    ((outerLayerFrequency z 2)⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph (outerLayerFrequency z 2) φ w))
  have trial := center.scheduled_trial_state (Ψ := Ψ) window.positive_packet_window scales.1 (le_refl (2:ℝ))
    coeff (angle := Angle.profile ℓ) (amplitude := a) P hN hPeak amp (hGrad.trans orders) peak common orders stateGate
  refine ⟨seed,first,next,R,Z₀,correction,step,Φ,window,parent,hμ,hseed,initial,oldGrad,same,target,grad,anti,
    clock,curvature,physical,velocity,history,support,center,hτ,hn,ξ,u,family,wave,frame,
    D,F,F₁,Z,Z₁,geom,early,coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,
    gRead,P,reflect,second,common,?_⟩
  have margins := (trial.2.2.2 (Prod.snd ∘ trialState) (Prod.fst ∘ trialState) (fun _ _ => rfl)).1
  cases choice : newtonOrder with
  | none => exact margins
  | some b =>
    refine ⟨margins,?_⟩
    intro Rcorr radius
    have data := graphs hμ (parent.radius_ge_one.trans oldR) radius window.positive_packet_window center
      onFlow coeff P hGrad orders price peak amp common
    have read : ScheduledPacketPhysicalNewtonGraphs window.solves.positiveTime (outerLayerFrequency z 2)
        Rcorr order.val order.property N (fun w => (coeff.V w,coeff.C w)) φ
        (fun i w => P.mean i w.1+P.oscillation i w) := data
    have chosenOrder : order = b := by simp only [order,choice,Option.getD_some]
    rw [chosenOrder] at read
    exact read

end ChaplyginBlowup.Seed
