import ChaplyginBlowup.OuterPositiveUpdateFromExactPacket

/-! The same second exact solution has a third exact child, with the
Sobolev, radial and central comparisons of §6.5 on their original clocks. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 23000 in
set_option maxHeartbeats 70000000 in
/-- Construct the actual second-to-third update from the manuscript seed.
An arbitrary positive allowance for the third radial increment is fixed
before choosing Mach. With `keepRadial`, the physical gradient array and both
moments of its own doubled envelope are retained on the original seed clock.
With `keepCurvature` the same closed comparisons include the full signed pressure
increment at retained order at least two, with the remaining seed-time margin. -/
theorem exists_actual_second_to_third_outer_layer_update
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (keepRadial : Bool := false)
    (keepCurvature : Bool := false) (keepSeedState : Bool := false) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ Cflow : ℝ) (N₂ : ℕ),
      ∀ q₃ : ℕ, 1 ≤ q₃ →
      let b := max (q₃+6) (max (bStar+6) (bLin+10))
      let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
      let h₆ : 6 ≤ b := (by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)
      ∃ (Bphys γ Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 ≤ Bphys ∧ 0 < γ ∧ 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q₃+20)) ≤ Nmin ∧
      ∀ N : ℕ, Nmin ≤ N → ∀ degree : ℕ, 101 ≤ degree → ∃ Ecap Rexp : ℝ, 0 < Ecap ∧ 1 ≤ Rexp ∧
      ∀ {allowance : ℝ}, 0 < allowance → ∀ᶠ μ : ℝ in 𝓝[>] 0,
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
        (let clock := μ*first.nextPacketStop ≤ seedTime
         let charge := fun j => outerRadialClockCharge (10*(2*(64*Real.exp 6+1)+3)) z (seedTime/μ) j
         let radial := Summable charge ∧ (∑' j, charge j) < allowance*μ^2
         if keepCurvature then clock ∧ radial ∧ Summable (outerPositivePacketHessianCharge μ z) ∧
           (∑' j,outerPositivePacketHessianCharge μ z j) < min allowance (1/2)
         else if keepRadial then clock ∧ radial else clock) ∧
        SecondPacketSeedClockCurvature seedTime CH first next ∧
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
            OuterPacketFinitePrefix next window.solves.positiveTime Φ m₀ u D Z R Ecap N (some ⟨b,h₆⟩)
              (some (fun Rmean trial => OuterComparedPacket next Φ m₀ u D.amplitude R Rmean Rexp (seedTime/μ)
                allowance Dq CflowNew q₃ N trial (if keepCurvature then some (fun Rcorr flow env =>
                  MeasuredPacketEnvelopeOnParent next Φ Rmean Dq N Rcorr env ∧
                  ClosedPacketRadialEstimate next flow env ∧
                  (2 ≤ q₃ → ThirdPacketSeedClockCurvature seedTime CH next flow))
                else if keepRadial then some (fun Rcorr flow env =>
                  MeasuredPacketEnvelopeOnParent next Φ Rmean Dq N Rcorr env ∧
                  ClosedPacketRadialEstimate next flow env) else none))) := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ :=
    exists_actual_third_packet_exact_correction basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ (keepSeedState := keepSeedState)
  have hRm : 0 < s+11+s/η := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cflow,N₂,Csolver,_,pick⟩ := choose q₂ hq₂
  refine ⟨Dq₂,Cflow,N₂,?_⟩
  intro q₃ hq₃ b hbNew h₆
  obtain ⟨Bphys,γ,Cq,Dq,CflowNew,Nmin,hBphys,hγ,hCq,hFlowNew,hDq,hNmin,prepare⟩ := pick q₃
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
  let Cnew := max CflowNew (dLow*Bphys)
  refine ⟨Bphys,γ,Cq,Dq,Cnew,Nmin,hBphys,hγ,hCq,hFlowNew.trans (le_max_left _ _),hDq,hNmin,?_⟩
  intro N hN degree hDegree
  obtain ⟨Ecap,Rexp,hEcap,hRexp,build⟩ := prepare N hN degree hDegree
  have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left _ _).trans (hNmin.trans hN))
  have order : Dq+(q₃:ℝ)+20 ≤ (N:ℝ) := calc
    _ ≤ (⌈Dq⌉₊:ℝ)+q₃+20 := by gcongr; exact Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (hNmin.trans hN)) :
      ⌈Dq⌉₊+q₃+20 ≤ N)
  refine ⟨Ecap,Rexp,hEcap,hRexp,?_⟩
  intro allowance hShare
  let ε := (secondPacketReservedCap_spec basis bLin bStar hLin).choose
  have use := eventually_outer_update_from_exact_packet q₃ N bLin b hq₃ h₂ hLin hbNew
    (max Cflow 0) packetNextParentDerivativeCost (CH+outerPacketHessianCost) Ecap Rexp allowance ε Csolver
    Bphys γ Cq Dq CflowNew (le_max_right _ _) packetNextParentDerivativeCost_pos.le hEcap.le
    hShare hγ.le hFlowNew order true true
  have hK : 0 < 10*(2*(64*Real.exp 6+1)+3) := by positivity
  filter_upwards [build,fast.eventually use,fast.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_outer_quarter_frequency_pays_mach_inverse hMach zero_lt_one,
    eventually_closed_radial_estimate_of_measured_envelope hMach Rexp,
    eventually_outer_weighted_radialCost_sum_at_mach hMach hK hShare,
    eventually_outer_packet_signed_hessian_sum_for_gradient outerPacketVelocityGradientCost_pos.le hMach
      (lt_min hShare (by norm_num : (0:ℝ) < 1/2))] with μ chosen attach hz quarter closed series signedCost
  intro X z seedTime CHnext absolute tolerance f₂ Bflow cost
  obtain ⟨seed,first,next,R,Z₀,correction,step,Φ,window,bounds,hμ,hseed,initial,oldGrad,same,target,grad,anti,
    clock,curvature,physical,velocity,history,support,center,hτ,hn,ξ,u,family,wave,frame,D,F,F₁,Z,Z₁,
    geom,relative,correct⟩ := chosen
  have hTime : 0 ≤ seedTime := (mul_nonneg hμ.le correction.solves.positiveTime.le).trans clock
  have clockBudget : μ*(seedTime/μ) ≤ 1 := by
    rw [show μ*(seedTime/μ) = seedTime by field_simp]
    exact bounds.seed_time_le_one
  have flowCost := outer_packet_flow_cost_le_square (z := z) (n := 1) Cflow (hz.trans (initial_scale_le_outerFastScale hz 1))
  have compared := attach (parent := next) hμ bounds.mach_le_one (quarter 1).1 (clock.trans bounds.seed_time_le_one)
    (div_nonneg hTime hμ.le) clockBudget bounds.radius_ge_one flowCost window center velocity family frame geom relative
    (some ⟨b,h₆⟩) correct
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,agree,oldR,meanCap,hGrad,orders,price,peak,gRead,P,reflect,
    second,common,graphs,built⟩ := compared
  refine ⟨seed,first,next,R,Z₀,correction,step,Φ,window,bounds,hμ,hseed,initial,oldGrad,same,target,grad,anti,
    ?_,curvature,physical,velocity,history,support,center,hτ,hn,ξ,u,family,wave,frame,D,F,F₁,Z,Z₁,
    geom,relative,coeff,Ψ,g,Rmean,Ucost,Ugrad,agree,oldR,meanCap,hGrad,orders,price,peak,gRead,P,reflect,
    second,common,graphs,?_⟩
  · have seedLe : seedTime ≤ 1 := bounds.seed_time_le_one
    have room := series (seedTime/μ) (div_nonneg hTime hμ.le)
      (by simpa only [div_eq_mul_inv,one_mul] using
        mul_le_mul_of_nonneg_right seedLe (inv_nonneg.mpr hμ.le))
    cases keepCurvature with
    | true => exact ⟨clock,by simpa only [outerRadialClockCharge,mul_assoc] using room,signedCost⟩
    | false =>
      cases keepRadial with
      | false => exact clock
      | true => exact ⟨clock,by simpa only [outerRadialClockCharge,mul_assoc] using room⟩
  · apply built.with_radial_readout
    intro Rcorr third sol update hRadius meanBound radiusBound sameChild readout
    obtain ⟨measured,pressure⟩ := readout
    have cut : Dq+4 ≤ (N:ℝ) := by linarith only [order,(Nat.cast_nonneg q₃ : (0:ℝ) ≤ q₃)]
    have radial := closed update sol sameChild (zero_lt_one.trans_le (bounds.radius_ge_one.trans oldR))
      (zero_lt_one.trans_le hRadius) cut (meanBound.trans radiusBound) radiusBound measured
    cases keepCurvature with
    | true =>
      exact ⟨measured,radial,fun retain => curvature.on_successor (pressure retain) hμ window.stop_inside.le
        ⟨hTime,bounds.seed_time_le_one⟩ signedCost.1 (signedCost.2.le.trans (min_le_right _ _))⟩
    | false =>
      cases keepRadial with
      | false => trivial
      | true => exact ⟨measured,radial⟩

end ChaplyginBlowup.Seed
