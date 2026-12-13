import ChaplyginBlowup.ActualThirdPacketNormalizedAmplitude
import ChaplyginBlowup.OuterMaterialPacketTargetFrame
import ChaplyginBlowup.OuterMaterialPacketRelativeSize

/-! From the manuscript seed through the second exact solution to all
forward frame and relative size estimates for its third packet. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame
open scoped Topology RealInnerProductSpace ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The estimates for the finite-profile construction refer to one material
wave, with the next frame measured at its own target. -/
def OuterPacketGeometricEstimates {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1))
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
    IsOuterPacketPhysicalWave parent Φ m₀ u ∧ OuterMaterialPacketTargetFrame parent Φ u ∧
    ∃ D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1)))),
      ∃ F F₁ Z Z₁, IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁ ∧
        OuterPacketRelativeSize D (outerFrameScale z (n+1)) P

/-- Measurements on the actual second Newton solution at a specified cutoff
for the third packet's forward geometry. -/
def SecondNewtonGeometricPacket
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (s η δ L Dinit CH Dq₂ CflowNew profileCost : ℝ)
    (cap : Ioc (0:ℝ) 1) (q₁ q₂ N₂ : ℕ) (μ : ℝ) (retainParent keepSeedState keepTrial : Bool) : Prop :=
  let Rm := s+11+s/η
  let X := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let seedTime : ℝ := 6*X^(-(498:ℝ))
  let CH₂ := CH+outerPacketHessianCost
  let absolute := CH₂*outerShearSize z 1*outerShearSize z 2
  let freq := outerLayerFrequency z 1
  let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
  ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
    (R : ℝ) (Z : SpaceTime → SoundState)
    (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
    (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
    seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) seed.flow ∧
    first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
    (if keepTrial then next.flow = correction.flow ∧ SecondNewtonFiniteTrialOnFirstParent first N₂ R profileCost Z ∧
      ∃ Rfirst : ℝ, Rfirst ≤ R ∧ FixedOrderFirstNewtonOnSeed q₁ bLin seed first Rfirst ∧
        FirstPacketInitialHistoryAtOrder q₁ (outerLayerFrequency z 0) seed.flow first.flow ∧
        FirstPacketStateIncrementOnSeed seed.flow first.flow ((outerSlowWidth z 0+6*outerSlowWidth z 1)/μ) μ
      else next.flow = correction.flow) ∧ next.target = first.nextPacketTarget ∧
    next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
    OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
    SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
    SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
    OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
    ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
    OuterPacketPositiveRayHistory next seedTime absolute Φ ∧ OuterPreviousFrameOnClosedWindow first next ∧
    OuterPacketPhysicalSupportRadius next Φ ∧ μ*first.nextPacketStop ≤ seedTime ∧
    let geometry := OuterPacketGeometricEstimates next Φ packetNextParentDerivativeCost CH₂
    if retainParent then ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R ∧ geometry else geometry

/-- The original seed clock covers the full second Newton slab on which
the third packet's forward geometry is measured. The parent readout
retains its radial inverse tolerances along with this very wave. -/
theorem exists_actual_third_packet_forward_geometry_on_seed_clock_at_cutoff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (retainParent : Bool := false) (keepSeedState : Bool := false)
    (keepTrial : Bool := true) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ CflowNew : ℝ) (Nmin₂ : ℕ), 1 ≤ CflowNew ∧
        max 6 (max ⌈Dq₂⌉₊ (⌈Dq₂⌉₊+q₂+20)) ≤ Nmin₂ ∧
        ∀ N₂ : ℕ, Nmin₂ ≤ N₂ → ∃ profileCost : ℝ, 1 ≤ profileCost ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
          SecondNewtonGeometricPacket basis bLin bStar hLin s η δ L Dinit CH Dq₂ CflowNew profileCost cap q₁ q₂ N₂ μ retainParent keepSeedState keepTrial := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ :=
    exists_actual_third_packet_material_amplitude_at_cutoff basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ true (keepSeedState := keepSeedState) (keepTrial := keepTrial)
  let CM := 64*Real.exp 6+3
  let G₀ := CM+CH+1
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have oneG : 1 ≤ G₀ := by dsimp only [G₀]; linarith only [hCH,hCM]
  have hRm : 0 < s+11+s/η := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  let CH₂ := CH+outerPacketHessianCost
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cflow,Nmin₂,hFlow,order,atCutoff⟩ := choose q₂ hq₂
  refine ⟨Dq₂,Cflow,Nmin₂,hFlow,order,?_⟩
  intro N₂ cutoff
  obtain ⟨profileCost,oneCost,build⟩ := atCutoff N₂ cutoff
  refine ⟨profileCost,oneCost,?_⟩
  filter_upwards [build,self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (11:ℝ)),
    fast.eventually (eventually_first_child_activation_scales zero_lt_one),
    eventually_outer_material_packet_forward_geometry hMach packetNextParentDerivativeCost_pos.le CH₂ G₀ oneG,
    eventually_outer_material_packet_relative_size hMach packetNextParentDerivativeCost_pos.le CH₂]
    with μ input positive hz scales forward relative
  unfold SecondNewtonGeometricPacket
  intro Rm X z seedTime CHnext absolute freq cost
  have hμ : 0 < μ := positive
  obtain ⟨seed,first,next,R,Z,correction,step,Φ,hseed,initial,parent,same,target,gradient,antitone,
    window,radial,center,curvature,velocity,physical,history,seedClock,_,_,firstBounds,support,parentBounds,wave⟩ := input
  have frame := center.next_window_frame hμ step window
  let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0
  let A := outerShearSize z 1
  have zeroA : 0 ≤ A := Real.exp_nonneg _
  have oldShear : outerShearSize z 0 ≤ A := scales.2.2.1
  have bounds (τ : ℝ) (ht : τ ∈ Icc (μ*next.target) (μ*next.nextPacketStop)) :
      ‖B τ‖ ≤ G₀*A ∧ ‖-(slowPressureSpatialHessian μ first.flow (τ,0)+(B τ).comp (B τ))‖ ≤ (G₀*A)^2 := by
    have inFirst := firstBounds τ ⟨(mul_pos hμ window.target_pos).le.trans ht.1,
      ht.2.trans (mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le)⟩
    have size : ‖B τ‖ ≤ CM*A := inFirst.1
    have hessian : ‖slowPressureSpatialHessian μ first.flow (τ,0)‖ ≤ CH*A^2 :=
      inFirst.2.trans (by rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left oldShear hCH) zeroA)
    have comp := (opNorm_comp_le (B τ) (B τ)).trans (mul_le_mul size size (norm_nonneg _) (mul_nonneg hCM zeroA))
    have scalar : CH ≤ (CH+1)^2 := by nlinarith only [sq_nonneg CH,hCH]
    refine ⟨size.trans (mul_le_mul_of_nonneg_right (by dsimp only [G₀]; linarith only [hCH]) zeroA),?_⟩
    rw [norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add hessian comp).trans ?_)
    dsimp only [G₀]
    nlinarith only [mul_le_mul_of_nonneg_right scalar (sq_nonneg A),
      mul_nonneg (mul_nonneg hCM (add_nonneg hCH zero_le_one)) (sq_nonneg A)]
  obtain ⟨hτ,hn,ξ,u,family,two,coeff,coord,size,diff,material,D,F,F₁,W,W₁,geom⟩ :=
    forward 0 step window frame history wave bounds
  have early := relative 1 geom history window coeff size
  let past : Fin 3 → ℝ := ![1,first.coupling,next.coupling]
  have start : past 0 = 1 := rfl
  have last : past (Fin.last 2) = next.coupling := rfl
  have ratios (i : Fin 2) : |past i.succ/past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹ := by
    obtain ⟨one,twoSteps⟩ := center.coupling_steps
    fin_cases i
    · change |first.coupling/1-1| ≤ _
      rw [div_one]
      exact one
    · exact twoSteps
  have hFrameScale : 12000 ≤ outerFrameScale z 0 :=
    (by norm_num : (12000:ℝ) ≤ 11^4).trans (pow_le_pow_left₀ (by norm_num) hz 4)
  have third := geom.target_frame_of_coupling_history material hμ ((by norm_num : (2:ℝ) ≤ 11).trans hz)
    hFrameScale step window past start last ratios
  have geometry : OuterPacketGeometricEstimates next Φ packetNextParentDerivativeCost CH₂ :=
    ⟨hτ,hn,ξ,u,family,two,coeff,coord,size,diff,material,third,D,F,F₁,W,W₁,geom,early⟩
  refine ⟨seed,first,next,R,Z,correction,step,Φ,hseed,initial,parent,same,target,gradient,antitone,
    window,radial,center,curvature,velocity,physical,history,frame,support,seedClock,?_⟩
  cases retainParent with
  | false => exact geometry
  | true => exact ⟨parentBounds,geometry⟩

/-- The previously selected minimum cutoff is an admissible choice. -/
theorem exists_actual_third_packet_forward_geometry_on_seed_clock
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (retainParent : Bool := false) (keepSeedState : Bool := false) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ CflowNew : ℝ) (N₂ : ℕ), ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let Rm := s+11+s/η
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let seedTime : ℝ := 6*X^(-(498:ℝ))
      let CH₂ := CH+outerPacketHessianCost
      let absolute := CH₂*outerShearSize z 1*outerShearSize z 2
      let freq := outerLayerFrequency z 1
      let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
        seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
        OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
        SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
        SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
        OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
        ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
        OuterPacketPositiveRayHistory next seedTime absolute Φ ∧ OuterPreviousFrameOnClosedWindow first next ∧
        OuterPacketPhysicalSupportRadius next Φ ∧ μ*first.nextPacketStop ≤ seedTime ∧
        let geometry := OuterPacketGeometricEstimates next Φ packetNextParentDerivativeCost CH₂
        if retainParent then ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R ∧ geometry else geometry := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ := exists_actual_third_packet_forward_geometry_on_seed_clock_at_cutoff
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ retainParent keepSeedState false
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro p hp
  obtain ⟨Dq,Cflow,Nmin,_,_,atCutoff⟩ := choose p hp
  obtain ⟨_,_,packet⟩ := atCutoff Nmin le_rfl
  exact ⟨Dq,Cflow,Nmin,packet⟩

/-- The early size, propagator and target frame of the third packet on
the second Newton solution. Both finite truncations have been chosen
before Mach. The next Newton correction is a separate construction. -/
theorem exists_actual_third_packet_forward_geometry
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ CflowNew : ℝ) (N₂ : ℕ), ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let Rm := s+11+s/η
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let seedTime : ℝ := 6*X^(-(498:ℝ))
      let CH₂ := CH+outerPacketHessianCost
      let absolute := CH₂*outerShearSize z 1*outerShearSize z 2
      let freq := outerLayerFrequency z 1
      let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
        seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
        OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
        SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
        SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
        OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
        ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
        OuterPacketPositiveRayHistory next seedTime absolute Φ ∧ OuterPreviousFrameOnClosedWindow first next ∧
        OuterPacketPhysicalSupportRadius next Φ ∧ OuterPacketGeometricEstimates next Φ packetNextParentDerivativeCost CH₂ := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ :=
    exists_actual_third_packet_forward_geometry_on_seed_clock basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cflow,N₂,build⟩ := choose q₂ hq₂
  refine ⟨Dq₂,Cflow,N₂,?_⟩
  filter_upwards [build] with μ chosen
  intro Rm X z seedTime CH₂ absolute freq cost
  obtain ⟨seed,first,next,R,Z,correction,step,Φ,seedData,initial,parent,same,target,gradient,anti,
    window,radial,center,curvature,velocity,physical,history,frame,support,_,geometry⟩ := chosen
  exact ⟨seed,first,next,R,Z,correction,step,Φ,seedData,initial,parent,same,target,gradient,anti,
    window,radial,center,curvature,velocity,physical,history,frame,support,geometry⟩

end ChaplyginBlowup.Seed
