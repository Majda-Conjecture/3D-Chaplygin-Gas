import ChaplyginBlowup.ActualThirdPacketFinitePrefix
import ChaplyginBlowup.SecondPacketPrescribedExact
import ChaplyginBlowup.PreparedPacketClosedPhysicalSolution

/-! Correct the third finite phase sum on the flow of the second exact
solution, at the frequency and activation time of the manuscript. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

/-- K's exact solution on this finite state, at the same weighted radius
as its Newton error estimates and corrected particle maps. -/
def ScheduledPacketExactCorrection {T : ℝ} (hT : 0 < T)
    (freq v Rold Rmean Rexp ε Csolver Bphys γ Cq Dq Cflow : ℝ)
    (q bLin b N : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (trial : SpaceTime → SoundState) : Prop :=
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
  ∃ (hf : 1 ≤ freq) (Rcorr : ℝ) (hR : 1 ≤ Rcorr),
    Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*v^2) ∧
    PreparedPacketCompleteChildOnGraph (d := 1/2) (D := 2) (ν := 1/2) (Cinv := 2)
      (κ₀ := 1/32) (Qmax := 1) (ε := ε) (Csolver := Csolver)
      (1+Real.log freq) dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4)
      hR q bLin b N hLin hb trial

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
/-- The flow solving the physical equation, its error against the prescribed
finite field, and the corrected particle maps all use one Newton output. -/
theorem ScheduledPacketExactCorrection.closed_physical_solution
    {T freq v Rold Rmean Rexp ε Csolver Bphys γ Cq Dq Cflow : ℝ}
    {q bLin b N : ℕ} {hT : 0 < T} {hLin : 5 ≤ bLin} {hb : bLin+10 ≤ b}
    {trial : SpaceTime → SoundState}
    (correct : ScheduledPacketExactCorrection hT freq v Rold Rmean Rexp ε Csolver Bphys γ Cq Dq Cflow
      q bLin b N hLin hb trial) :
    let I := Icc (0:ℝ) T
    let err := freq^(-(N:ℝ)+Dq)
    ∃ Rcorr : ℝ, 1 ≤ Rcorr ∧ Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*v^2) ∧
      Dq+(q:ℝ)+20 ≤ N ∧ err ≤ freq^(-(q:ℝ)-20) ∧
      ∃ (solution : ClosedSeedNewtonSolution trial T (5/4) Rcorr err q)
        (Φ : ℝ → Space ≃ₜ Space) (vNew : SpaceTime → Space) (u : I → Space → AcousticFibre),
        EqOn vNew (Function.uncurry solution.flow.v) (I ×ˢ (univ : Set Space)) ∧
        (∀ (t : I) x, flowSoundField solution.flow (t,x) = u t x) ∧
        ExactPacketWeightedFlowClass (5/4) Rcorr (1+Real.log freq) Cflow Φ vNew u := by
  intro I err
  obtain ⟨hf,Rcorr,hR,prev,mean,time,upper,raw⟩ := correct
  obtain ⟨_,vA,cA,_,_,hApprox,_,_,_,_,_,_,tail⟩ := raw
  obtain ⟨_,u,U,ζ,hSol,hInit,_,hParity,hState,_,hOrder,_,_,_,_,_,_,hSmooth,hTime,hDiff,hRep,hWeak,hL2,hWord,
    _,physical⟩ := tail
  obtain ⟨_,vNew,_,_,Φ,_,_,_,_,_,hPhysical,_,_,_,_,_,_,_,_,hFlow⟩ := physical
  obtain ⟨solution,same,read⟩ := ClosedSeedNewtonSolution.of_weighted_packet_readout hT u U ζ
    hApprox hSol hInit hParity hState hSmooth hTime hDiff hRep hWeak hL2 hWord hFlow
  have loss : err ≤ freq^(-(q:ℝ)-20) := Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hOrder])
  refine ⟨Rcorr,hR,prev,mean,time,upper,hOrder,loss,solution,Φ,vNew,u,?_,?_,hFlow⟩
  · intro w hw
    rw [same]
    exact (hPhysical ⟨w.1,hw.1⟩ w.2).2.trans (read ⟨w.1,hw.1⟩ w.2).1.symm
  · intro t x
    rw [same]
    change energyPairMap (((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⁻¹-1,(u (projIcc 0 T hT.le t) x).snd) = _
    rw [projIcc_of_mem hT.le t.property,inv_inv,add_sub_cancel_right]
    rfl

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
/-- Select the second exact solution and correct its third packet. Both
derivative orders, the truncation and its physical radius exponent
precede the small-Mach neighbourhood. The equation, error jets and
corrected flow use the finite trial at the prescribed third frequency. -/
theorem exists_actual_third_packet_exact_correction
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (keepSeedState : Bool := false) :
    let ε := (secondPacketReservedCap_spec basis bLin bStar hLin).choose
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ Cflow : ℝ) (N₂ : ℕ),
      ∃ Csolver : ℝ, 0 < Csolver ∧ ∀ q₃ : ℕ,
      let b := max (q₃+6) (max (bStar+6) (bLin+10))
      let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
      let h₆ : 6 ≤ b := (by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)
      ∃ (Bphys γ Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 ≤ Bphys ∧ 0 < γ ∧ 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q₃+20)) ≤ Nmin ∧
      ∀ N : ℕ, Nmin ≤ N → ∀ degree : ℕ, 101 ≤ degree → ∃ Ecap Rexp : ℝ, 0 < Ecap ∧ 1 ≤ Rexp ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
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
            OuterPacketFinitePrefix next window.solves.positiveTime Φ m₀ u D Z R Ecap N (some ⟨b,h₆⟩)
              (some (fun Rmean trial => ScheduledPacketExactCorrection window.solves.positiveTime
                (outerLayerFrequency z 2) (outerFastScale z 1) R Rmean Rexp ε Csolver Bphys γ Cq Dq CflowNew
                q₃ bLin b N hLin hb trial)) := by
  intro ε
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ :=
    exists_actual_third_packet_finite_prefix basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ (keepSeedState := keepSeedState)
  have hRm : 0 < s+11+s/η := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have localScale := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).comp fast
  have tol := (secondPacketReservedCap_spec basis bLin bStar hLin).choose_spec
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cflow,N₂,select⟩ := choose q₂ hq₂
  let CH₂ := CH+outerPacketHessianCost
  obtain ⟨Csolver,hCsolver,pick⟩ := exists_positive_packet_exact_correction_on_prescribed_prefix basis
    (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (0:ℝ) < 1/32) (zero_le_one : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by norm_num) bLin bStar hLin
    (max Cflow 0) packetNextParentDerivativeCost (positivePacketProfileHessianCost CH₂)
    (le_max_right _ _) packetNextParentDerivativeCost_pos.le outerPacketVelocityGradientCost
    outerPacketVelocityGradientCost_pos.le
  refine ⟨Dq₂,Cflow,N₂,Csolver,hCsolver,?_⟩
  intro q₃ b hbNewton h₆
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,correct⟩ := pick q₃
  refine ⟨Bphys,γ,Cq,Dq,CflowNew,Nmin,hBphys,hγ,hCq,hFlowNew,hDq,hNmin,?_⟩
  intro N hN degree hDegree
  have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left _ _).trans (hNmin.trans hN))
  obtain ⟨Ecap,hEcap,build⟩ := select N h₂ degree hDegree
  let Er := max 1 (45*Ecap)
  obtain ⟨Rexp,hRexp,correctAt⟩ := correct hN degree (Cmajor := 1) (Ecap := Ecap) (Er := Er)
    le_rfl hEcap.le (zero_le_one.trans (le_max_left _ _)) tol.1 tol.2.1 tol.2.2.1
  have newton := eventually_second_packet_physical_newton_graphs_and_residual_caps b h₆ N h₂
    packetNextParentDerivativeCost Ecap packetNextParentDerivativeCost_pos.le hEcap.le
  refine ⟨Ecap,Rexp,hEcap,hRexp,?_⟩
  filter_upwards [build,localScale.eventually correctAt,localScale.eventually newton,
    localScale.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_outer_quarter_frequency_pays_mach_inverse hMach zero_lt_one] with μ chosen solve graphs oneV quarter
  intro X z seedTime CHnext absolute tolerance f₂ Bflow cost
  obtain ⟨seed,first,next,R,Z₀,correction,step,Φ,window,bounds,hμ,hseed,initial,oldGrad,same,target,grad,anti,
    clock,curvature,physical,velocity,history,support,center,hτ,hn,ξ,u,family,wave,frame,D,F,F₁,Z,Z₁,
    geom,relative,profiles⟩ := chosen
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,
    reflect,second,common,margins⟩ := profiles
  let v := outerFastScale z 1
  have mono {a b : ℝ} (h : a ≤ b) : Real.exp (a*v^2) ≤ Real.exp (b*v^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg v))
  have prev : R ≤ Real.exp (Er*v^2) := bounds.radius_upper.trans
    (by simpa only [one_mul] using mono (le_max_left 1 (45*Ecap)))
  have mean : Rmean ≤ Real.exp (Er*v^2) := radius.trans (max_le prev (mono (le_max_right _ _)))
  have parity (t : ℝ) (ht : t ∈ Icc (0:ℝ) next.nextPacketStop) (x : Space) :
      next.flow.ρ t (-x) = next.flow.ρ t x ∧ next.flow.v t (-x) = -next.flow.v t x := by
    rw [same]
    exact correction.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
  have literal := center.1.literal_second_packet_reflection hμ window.positive_packet_window
    parity family.positive_profile_history D.amplitude
  let S := Icc (0:ℝ) next.nextPacketStop ×ˢ (univ : Set Space)
  have oldOdd (w : SpaceTime) (hw : w ∈ S) :
      (coeff.V (soundSpaceReflect w),coeff.C (soundSpaceReflect w)) = soundStateReflect (coeff.V w,coeff.C w) := by
    rcases w with ⟨t,x⟩
    have hx : (t,-x) ∈ S := ⟨hw.1,mem_univ _⟩
    have h := parity t hw.1 x
    change (coeff.V (t,-x),coeff.C (t,-x)) = (-coeff.V (t,x),coeff.C (t,x))
    simp only [coeff.velocity_agree hw,coeff.velocity_agree hx,coeff.sound_eq hw,coeff.sound_eq hx,
      Function.uncurry_apply_pair,h.1,h.2]
  have amp (t : Icc (0:ℝ) next.nextPacketStop) :=
    And.intro (mul_pos relative.2.2.2.2.1 (gRead t).2.1) (gRead t).2.2.1
  have radialSmall : 7*(3*(cap:ℝ)+δ*μ^2) ≤ ε/2 := by
    have bound := bounds.radial.inverses.trans (min_le_right _ _)
    linarith only [bound,tol.1]
  have exactThird := solve (child := positivePacketParent next) hμ bounds.mach_le_one (quarter 1).1 (clock.trans bounds.seed_time_le_one)
    (bounds.radius_ge_one.trans oldR) prev mean bounds.activation_floor (outer_packet_flow_cost_le_square (z := z) (n := 1) Cflow oneV)
    window.positive_packet_window center
    (fun t x => (velocity ⟨t,t.property.1,t.property.2.trans window.stop_inside.le⟩ x).1)
    physical (by norm_num) bounds.radial.radial radialSmall onFlow coeff family.positive_profile_history
    geom.positive_profile_geometry relative.2.1 relative.2.2.1 relative.2.2.2.1 P hGrad orders price peak
    amp common oldOdd (fun w hw => (literal w.1 hw.1 w.2).1) reflect second
  refine ⟨seed,first,next,R,Z₀,correction,step,Φ,window,bounds,hμ,hseed,initial,oldGrad,same,target,grad,anti,
    clock,curvature,physical,velocity,history,support,center,hτ,hn,ξ,u,family,wave,frame,
    D,F,F₁,Z,Z₁,geom,relative,coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,
    gRead,P,reflect,second,common,⟨margins,?_⟩,exactThird⟩
  intro Rcorr hR
  exact graphs hμ (bounds.radius_ge_one.trans oldR) hR window.positive_packet_window center
    onFlow coeff P hGrad orders price peak amp common

end ChaplyginBlowup.Seed
