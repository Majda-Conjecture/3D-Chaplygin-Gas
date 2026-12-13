import ChaplyginBlowup.PositivePacketSeedClockCurvature
import ChaplyginBlowup.SecondPacketFiniteEnthalpyAtFrequency
import ChaplyginBlowup.ActualThirdPacketExactCorrection
import ChaplyginBlowup.SecondPacketComparisonsOnCorrectedPrefix
import ChaplyginBlowup.SecondPacketFiniteCenterReadout
import ChaplyginBlowup.SecondPacketTargetFrame

/-! Attach the old-time Sobolev comparison, radial increment and center
shear to the same positive packet correction on its physical parent. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

/-- The transport radius is measured on the predecessor's physical particle
map over the whole closed time window of this packet. -/
def MeasuredPacketEnvelopeOnParent {μ z : ℝ} {j : ℕ} (parent : ExactOuterLayer μ z j)
    (Φ : ℝ → Space ≃ₜ Space) (Rmean Dq : ℝ) (N : ℕ) (Rcorr : ℝ) (b : ℝ → ℝ) : Prop :=
  let u := outerFastScale z j
  let r := (Real.exp (-8*u)/2)*closedFlowJacobianSup parent.nextPacketStop Φ
  MeasuredOuterPacketRadialEnvelope μ u (outerLayerFrequency z j) r Rmean Rcorr Dq N b

/-- The exact layer constructed from a specified physical trial. Its previous-time
comparison, center matrix and next particle window all use this same solution. -/
def OuterComparedPacket {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z (n+1))
    (Φ : ℝ → Space ≃ₜ Space) (m₀ : Space) (u : Space → ℝ → Space)
    (α Rold Rmean Rexp Tbudget allowance Dq Cnew : ℝ) (q N : ℕ) (trial : SpaceTime → SoundState)
    (onRadial : Option (ℝ → Flow → (ℝ → ℝ) → Prop) := none) : Prop :=
  let T := parent.nextPacketStop
  let I := Icc (0:ℝ) T
  let freq := outerLayerFrequency z (n+1)
  let G := 1+Real.log freq
  let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (n+1)
  let νr := (volume : Measure ℝ).restrict (Ioi 0)
  let ℓ := Real.exp (-8*outerFastScale z (n+1))
  let normal (t : ℝ) := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (t,0)).adjoint m₀
  let amp (t : ℝ) := u 0 (μ*t)
  let height (t : ℝ) := α*(‖normal t‖*‖amp t‖)/ℓ
  ∃ (Rcorr : ℝ) (child : ExactOuterLayer μ z (n+2))
    (correction : ClosedSeedNewtonSolution trial T (5/4) Rcorr (freq^(-(N:ℝ)+Dq)) q)
    (step : ExactOuterLayerUpdate q outerPacketVelocityGradientCost cost parent child),
    1 ≤ Rcorr ∧ Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*(outerFastScale z n)^2) ∧
    child.flow = correction.flow ∧ child.target = parent.nextPacketTarget ∧
    child.normal = unit (normal child.target) ∧ child.amplitudeDirection = unit (amp child.target) ∧
    height child.target = outerShearSize z (n+2) ∧
    ⟪child.normal,child.parentGradient child.normal⟫_ℝ ≤ -(40*(μ*child.target-μ*parent.target))⁻¹ ∧
    |child.coupling/parent.coupling-1| ≤ 22*(outerFrameScale z (n+1) ^ 4)⁻¹ ∧
    |Real.log child.coupling| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ ∧
    AntitoneOn step.envelope (Ioi 0) ∧ Measurable step.envelope ∧
    (let mixed := eLpNorm step.envelope 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm step.envelope 4 νr ≤
       ENNReal.ofReal (allowance*μ^2)
     match onRadial with
     | none => mixed
     | some read => mixed ∧ read Rcorr child.flow step.envelope) ∧
    (∃ E : I → Space →L[ℝ] Space, ∀ s,
      ‖E s‖ ≤ freq^(-(1/4):ℝ) ∧ spatialMatrixFrobeniusNorm (E s) ≤ freq^(-(1/4):ℝ) ∧
      μ⁻¹ • fderiv ℝ (child.flow.v s) 0 = μ⁻¹ • fderiv ℝ (parent.flow.v s) 0+
        height s • (innerSL ℝ (unit (normal s))).smulRight (unit (amp s))+E s) ∧
    ∃ (Φnext : ℝ → Space ≃ₜ Space) (velocity : SpaceTime → Space) (state : I → Space → AcousticFibre),
    (∀ (s : I) x, child.flow.v s x = velocity (s,x) ∧
      (child.flow.ρ s x)⁻¹ = (state s x).fst+1 ∧ child.flow.v s x = (state s x).snd) ∧
    ExactPacketWeightedFlowClass (5/4) Rcorr G Cnew Φnext velocity state ∧
    OuterParentOnNextWindow child T Rcorr (Cnew*G) packetNextParentDerivativeCost Φnext

/-- Read a further radial conclusion on the very same update and correction. -/
theorem OuterComparedPacket.with_radial_readout
    {μ z α Rold Rmean Rexp Tbudget allowance Dq Cnew : ℝ} {n q N : ℕ}
    {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space} {m₀ : Space} {u : Space → ℝ → Space}
    {trial : SpaceTime → SoundState} {raw : ℝ → Flow → (ℝ → ℝ) → Prop}
    {out : Option (ℝ → Flow → (ℝ → ℝ) → Prop)}
    (built : OuterComparedPacket parent Φ m₀ u α Rold Rmean Rexp Tbudget allowance Dq Cnew q N trial (some raw))
    (read : ∀ (R : ℝ) (child : ExactOuterLayer μ z (n+2))
      (corr : ClosedSeedNewtonSolution trial parent.nextPacketStop (5/4) R ((outerLayerFrequency z (n+1))^(-(N:ℝ)+Dq)) q)
      (step : ExactOuterLayerUpdate q outerPacketVelocityGradientCost
        (outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (n+1)) parent child),
      1 ≤ R → Rmean ≤ R → R ≤ Real.exp (Rexp*(outerFastScale z n)^2) → child.flow = corr.flow →
      raw R child.flow step.envelope →
      match out with | none => True | some claim => claim R child.flow step.envelope) :
    OuterComparedPacket parent Φ m₀ u α Rold Rmean Rexp Tbudget allowance Dq Cnew q N trial out := by
  obtain ⟨R,child,corr,step,hR,old,mean,time,upper,same,target,normal,amp,height,compression,ratio,logC,anti,
    meas,⟨mixed,rawData⟩,rest⟩ := built
  refine ⟨R,child,corr,step,hR,old,mean,time,upper,same,target,normal,amp,height,compression,ratio,logC,
    anti,meas,?_,rest⟩
  cases out with
  | none => exact mixed
  | some claim => exact ⟨mixed,read R child corr step hR mean upper same rawData⟩

/-- The fixed geometric threshold for the nesting of physical particle windows.
It is independent of the chosen orders and the costs of each Newton solve. -/
def outerPacketWindowThreshold : ℝ :=
  max 2 (eventually_atTop.1 eventually_exact_outer_next_window_on_corrected_particles).choose

/-- All comparisons and the next particle map for an already corrected finite
packet on its specified global layer. The center coupling is measured on the
whole history that starts at the original seed. -/
def PositivePacketComparisonAtLayer (q N bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Cflow Cnext CH Ecap Rexp allowance ε Csolver Bphys γ Cq Dq CflowNew Cnew : ℝ)
    (keepCoefficients keepCurvature : Bool) (z : ℝ) (n : ℕ) : Prop :=
  ∀ {μ U R Bflow seedTime absolute budget ζ Tbudget : ℝ}
      {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
      {activation : PacketActivationTime (outerFastScale z n)},
      0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp ((outerFastScale z n)^(3/2:ℝ)/4) →
      μ*U ≤ 1 → 0 ≤ Tbudget → μ*Tbudget ≤ 1 → 1 ≤ R →
      Bflow ≤ Cflow*(1+(outerFastScale z n)^2) →
      ∀ (window : OuterParentOnNextWindow parent U R Bflow Cnext Φ),
      FirstChildSecondCenterData (positivePacketParent parent) U R Bflow Cnext seedTime absolute budget ζ Φ activation →
      OuterClosedSlowVelocityGradient μ U (outerShearSize z (n+1)) parent.flow →
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
        (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
      ∀ {hL : 0 < μ*parent.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsOuterPacketAmplitudeFamily parent Φ CH hL m₀ hn ξ u → OuterMaterialPacketTargetFrame parent Φ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1))))}
        {F F₁ Z Z₁ : ℝ → ℝ} {hist : ℝ}, IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁ →
      OuterPacketRelativeSize D (outerFrameScale z (n+1)) hist →
      ∀ (jetOrder : Option {k : ℕ // 6 ≤ k}),
      OuterPacketFinitePrefix parent window.solves.positiveTime Φ m₀ u D Z R Ecap N jetOrder
        (some (fun Rmean trial => ScheduledPacketExactCorrection window.solves.positiveTime (outerLayerFrequency z (n+1))
          (outerFastScale z n) R Rmean Rexp ε Csolver Bphys γ Cq Dq CflowNew q bLin b N hLin hb trial)) →
      OuterPacketFinitePrefix parent window.solves.positiveTime Φ m₀ u D Z R Ecap N jetOrder
        (some (fun Rmean trial => OuterComparedPacket parent Φ m₀ u D.amplitude R Rmean Rexp Tbudget allowance
          Dq Cnew q N trial (if keepCurvature then some (fun Rcorr flow env =>
            MeasuredPacketEnvelopeOnParent parent Φ Rmean Dq N Rcorr env ∧
            (2 ≤ q → PositivePacketHessianIncrement parent flow))
          else if keepCoefficients then some (fun Rcorr _ env =>
            MeasuredPacketEnvelopeOnParent parent Φ Rmean Dq N Rcorr env) else none)))

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 23000 in
set_option maxHeartbeats 70000000 in
/-- Pay the order-dependent estimates at the current layer's fast scale while
preserving the original global time window and all earlier coupling ratios. -/
theorem eventually_outer_update_at_local_packet_scale
    (q N bLin b : ℕ) (hq : 1 ≤ q) (hN : 2 ≤ N) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Cflow Cnext CH Ecap Rexp allowance ε Csolver Bphys γ Cq Dq CflowNew : ℝ)
    (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) (hShare : 0 < allowance)
    (hγ : 0 ≤ γ) (hFlowNew : 1 ≤ CflowNew) (order : Dq+(q:ℝ)+20 ≤ N) (keepCoefficients : Bool := false)
    (keepCurvature : Bool := false) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let Cnew := max CflowNew (dLow*Bphys)
    ∀ᶠ threshold : ℝ in atTop, ∀ {z : ℝ}, outerPacketWindowThreshold ≤ z →
      ∀ n : ℕ, threshold ≤ outerFastScale z n →
      PositivePacketComparisonAtLayer q N bLin b hLin hb Cflow Cnext CH Ecap Rexp allowance
        ε Csolver Bphys γ Cq Dq CflowNew Cnew keepCoefficients keepCurvature z n := by
  intro d₀ k₀ dLow Cnew
  let CHp := positivePacketProfileHessianCost CH
  obtain ⟨zC,compares⟩ := eventually_atTop.1 (eventually_positive_packet_comparisons_on_corrected_prefix
    q N hq (one_le_two.trans hN) Cflow Cnext CHp Ecap Rexp allowance hFlow hNext hEcap hShare
    outerPacketVelocityGradientCost outerPacketVelocityGradientCost_pos.le true)
  obtain ⟨zF,readCenter⟩ := eventually_atTop.1 (eventually_positive_packet_finite_center_readout
    N hN Cflow Cnext CHp Ecap hFlow hNext hEcap outerPacketVelocityGradientCost outerPacketVelocityGradientCost_pos.le)
  obtain ⟨zH,finiteEnthalpy⟩ := eventually_atTop.1
    (eventually_second_packet_finite_enthalpy_at_frequency N hN Cflow Cnext Ecap hFlow hNext hEcap)
  obtain ⟨zR,_,payRadius⟩ := exists_outer_packet_quarter_frequency_budget Rexp 1 zero_lt_one
  obtain ⟨zG,localOrder⟩ := eventually_atTop.1 (eventually_packetNextParentOrderCost_le Cnew)
  filter_upwards [eventually_ge_atTop zC,eventually_ge_atTop zF,eventually_ge_atTop zR,
    eventually_ge_atTop zH,eventually_ge_atTop (10:ℝ),eventually_ge_atTop zG]
    with threshold paidC paidF paidR paidH ten paidG
  intro z hGlobal n large
  have hz : 1 ≤ z := (one_le_two.trans (le_max_left _ _)).trans hGlobal
  intro μ U R Bflow seedTime absolute budget ζ Tbudget parent Φ activation hμ hμ₁ mach clock timeBudget clockBudget
    hR flowCost window center velocity m₀ hL hn ξ u family frame D F F₁ Z Z₁ hist geom relative jetOrder input
  let v := outerFastScale z n
  let T := parent.nextPacketStop
  let I := Icc (0:ℝ) T
  let t : I := ⟨parent.nextPacketTarget,(window.target_pos.trans window.advance).le,window.target_before_stop.le⟩
  let ℓ := Real.exp (-8*outerFastScale z (n+1))
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
  let m (s : I) := (velocityJacobian Y (s,0)).adjoint m₀
  let amp (s : I) := u 0 (μ*s)
  let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,
    reflect,second,common,graphs,raw⟩ := input
  obtain ⟨hf,Rcorr,hRadius,oldCorr,meanCorr,timeCorr,upper,correct⟩ := raw
  have wp := window.positive_packet_window
  have grad (s : I) x : ‖μ⁻¹ • fderiv ℝ (parent.flow.v s) x‖ ≤ outerPacketVelocityGradientCost*outerShearSize z (n+1) :=
    (velocity ⟨s,s.property.1,s.property.2.trans window.stop_inside.le⟩ x).1
  have positive (s : I) := And.intro (mul_pos relative.2.2.2.2.1 (gRead s).2.1) (gRead s).2.2.1
  have oldAmp (s : I) (hs : (s:ℝ) ≤ parent.target) : D.amplitude*g s = D.amplitude := by
    rw [(gRead s).2.2.2 hs,mul_one]
  have cut : Dq+4 ≤ (N:ℝ) := by linarith only [order,(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  obtain ⟨A,M,comp,⟨measured,radial⟩⟩ := compares v (paidC.trans large) hμ timeBudget clockBudget hμ₁ mach clock
    (hR.trans oldR) (meanCorr.trans upper) upper flowCost wp center grad
    window.background.sound.some window.background.velocity.some onFlow coeff family.positive_profile_history
    geom.positive_profile_geometry relative.2.1 relative.2.2.1 relative.2.2.2.1 relative.2.2.2.2.1
    relative.2.2.2.2.2 P (hGrad.trans orders) orders price peak positive common oldAmp hLin hb hf hRadius cut correct
  obtain ⟨qFour,qFreq,qMach,smooth,midpoint,height⟩ := readCenter v (paidF.trans large)
    hμ hμ₁ mach clock (hR.trans oldR) flowCost wp center grad onFlow coeff family.positive_profile_history
    geom.positive_profile_geometry relative.2.1 relative.2.2.1 relative.2.2.2.1 P (hGrad.trans orders) orders price peak
    positive common
  have ray : D.targetTime = μ*(t:ℝ) ∧ D.M D.center D.targetTime = μ⁻¹ • fderiv ℝ (parent.flow.v t) 0 ∧
      D.r D.center D.targetTime = m t ∧ D.w D.center D.targetTime = amp t :=
    center.second_target_ray_identity hμ wp geom.positive_profile_geometry
  obtain ⟨rayTime,rayMatrix,rayNormal,rayAmp⟩ := ray
  have coupling : D.nextCoupling = frameMatrix (μ⁻¹ • fderiv ℝ (parent.flow.v t) 0) (unit (m t)) (unit (amp t)) 0 1 := by
    unfold PhysicalGeometryData.nextCoupling
    rw [rayMatrix,rayNormal,rayAmp]
    rfl
  have tilt : D.nextTilt = frameMatrix (μ⁻¹ • fderiv ℝ (parent.flow.v t) 0) (unit (m t)) (unit (amp t)) 2 1/D.nextCoupling := by
    unfold PhysicalGeometryData.nextTilt PhysicalGeometryData.nextCoupling
    rw [rayMatrix,rayNormal,rayAmp]
    rfl
  obtain ⟨_,_,_,ratio,cRange,logarithm,tiltRange,compression,_⟩ := frame
  have hCoupling := coupling.symm ▸ cRange
  have hTilt : D.nextTilt*(outerFrameScale z (n+2))^2 ∈ Icc (1/2) 2 := by
    rw [tilt,coupling]
    exact tiltRange
  have lpos : 0 < ℓ := Real.exp_pos _
  have lsmall : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by change -8*v^2 ≤ 0; nlinarith only [sq_nonneg v])
  have oldLe := window.advance.le.trans window.target_before_stop.le
  obtain ⟨child,correction,step,same,target,pNext,qNext,envEq,anti,meas,rBudget,Φnext,vNew,uNew,agree,weighted,parentData⟩ :=
    exists_outer_layer_update_of_same_corrected_graph (parent := parent) (ηangle := ℓ) (α := D.amplitude)
      hμ hq hLin hb hRadius window.solves.positiveTime oldLe t.property (grad t 0)
      φ a geom.comparison hz hf m amp rayTime rayMatrix rayNormal rayAmp hCoupling hTilt
      smooth qFour qFreq qMach lpos lsmall (fun s => (midpoint s).1) (fun s => (midpoint s).2.1)
      (fun s => (midpoint s).2.2.1) height
      (fun s => (midpoint s).2.2.2) comp radial
  have Gpos : 1 ≤ 1+Real.log (outerLayerFrequency z (n+1)) := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hCnew : 0 ≤ Cnew := zero_le_one.trans (hFlowNew.trans (le_max_left _ _))
  have hdLow : 0 ≤ dLow := Nat.cast_nonneg _
  have physical := parentData Gpos (le_add_of_nonneg_left zero_le_one) hγ hdLow
  have widen : dLow*(Bphys*(1+Real.log (outerLayerFrequency z (n+1)))) ≤ Cnew*(1+Real.log (outerLayerFrequency z (n+1))) :=
    (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans Gpos))
  have future := (eventually_atTop.1 eventually_exact_outer_next_window_on_corrected_particles).choose_spec z
    ((le_max_right _ _).trans hGlobal) hμ parent child correction Φnext same target window.target_pos.le hRadius timeCorr
    (upper.trans (payRadius v (paidR.trans large) 1).2.2.1) hCnew (localOrder v (paidG.trans large) 2) (physical.mono_distortion widen)
  have childCoupling : child.coupling = D.nextCoupling := by
    unfold ExactOuterLayer.coupling
    rw [step.parentAtTarget,target,pNext,qNext]
    exact coupling.symm
  obtain ⟨E,shear⟩ := correction.center_velocity_shear_from_finite_packet hq order smooth hμ qFour qFreq qMach
    lpos lsmall parent.flow φ a m amp (fun s => (midpoint s).1) (fun s => (midpoint s).2.1)
    (fun s => (midpoint s).2.2.1) (fun s => (midpoint s).2.2.2)
  have pressure (retain : 2 ≤ q) : PositivePacketHessianIncrement parent child.flow := by
    rw [same]
    apply correction.positive_packet_physical_hessian_increment parent.flow outerPacketVelocityGradientCost
      outerPacketVelocityGradientCost_pos.le hμ (ten.trans large) retain order smooth qFour qFreq qMach
    have finite := finiteEnthalpy v (paidH.trans large) hμ (hR.trans oldR) flowCost wp center
      onFlow coeff family.positive_profile_history geom.positive_profile_geometry P (common.mono le_rfl orders)
      price peak positive second
    obtain ⟨_,_,leading⟩ := center.profile_particles.physical_leading_hessian_of_closed_gradient
      hμ wp outerPacketVelocityGradientCost_pos.le grad family.positive_profile_history geom.positive_profile_geometry
      relative.2.1 relative.2.2.1 relative.2.2.2.1
    intro s x sound old H
    obtain ⟨_,_,val,gradient,hessian,rem,split,bound⟩ := finite s x
    let normal := (velocityJacobian Y (s,x)).adjoint m₀
    let freq := outerLayerFrequency z (n+1)
    let fast := leadingPacketEnthalpyHessian normal 1
      (⟪normal,velocityJacobian coeff.V (s,x) (a (s,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (s,x)))
    have soundEq : (fun y : Space => coeff.C (s,y)) = old :=
      funext (fun y => coeff.sound_eq ⟨s.property,mem_univ y⟩)
    have velocityEq : velocityJacobian coeff.V (s,x) = velocityJacobian (Function.uncurry parent.flow.v) (s,x) := by
      rw [velocityJacobian,velocityJacobian,eq_spatial_slice_of_eqOn coeff.velocity_agree s.property]
    refine ⟨val,gradient,hessian,fast,rem,?_,bound,?_⟩
    · rw [← soundEq]
      exact split
    · dsimp only [fast]
      have localHeight : D.hchild = outerShearSize (outerFastScale z n) 2 := geom.height
      rw [velocityEq,← localHeight]
      exact (leading s x (freq*φ (s,x))).2
  refine ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common,graphs,
    Rcorr,child,correction,step,hRadius,oldCorr,meanCorr,timeCorr,upper,same,target,?_,?_,?_,?_,?_,?_,anti,meas,
    ?_,⟨E,?_⟩,Φnext,vNew,uNew,agree,weighted.mono_cost (zero_le_one.trans Gpos) (le_max_left _ _),future⟩
  · rw [target]; exact pNext
  · rw [target]; exact qNext
  · rw [target]; exact height
  · rw [step.parentAtTarget,target,pNext]; exact compression
  · rw [childCoupling,coupling]; exact ratio
  · rw [childCoupling,coupling]; exact logarithm
  · cases keepCurvature with
    | true => exact ⟨rBudget,⟨A,M,measured,envEq⟩,pressure⟩
    | false =>
      cases keepCoefficients with
      | false => exact rBudget
      | true => exact ⟨rBudget,A,M,measured,envEq⟩
  · intro s
    rw [same]
    exact shear s

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 23000 in
set_option maxHeartbeats 70000000 in
/-- At fixed finite orders and costs this comparison applies at every positive
layer above one threshold. It uses the predecessor's actual closed paths and the
given finite sum and Newton output, including its own correction radius. -/
theorem eventually_outer_update_from_exact_packet
    (q N bLin b : ℕ) (hq : 1 ≤ q) (hN : 2 ≤ N) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Cflow Cnext CH Ecap Rexp allowance ε Csolver Bphys γ Cq Dq CflowNew : ℝ)
    (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) (hShare : 0 < allowance)
    (hγ : 0 ≤ γ) (hFlowNew : 1 ≤ CflowNew) (order : Dq+(q:ℝ)+20 ≤ N) (keepCoefficients : Bool := false)
    (keepCurvature : Bool := false) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let Cnew := max CflowNew (dLow*Bphys)
    ∀ᶠ z : ℝ in atTop, ∀ {μ U R Bflow seedTime absolute budget ζ Tbudget : ℝ} {n : ℕ}
      {parent : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
      {activation : PacketActivationTime (outerFastScale z n)},
      0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp ((outerFastScale z n)^(3/2:ℝ)/4) →
      μ*U ≤ 1 → 0 ≤ Tbudget → μ*Tbudget ≤ 1 → 1 ≤ R →
      Bflow ≤ Cflow*(1+(outerFastScale z n)^2) →
      ∀ (window : OuterParentOnNextWindow parent U R Bflow Cnext Φ),
      FirstChildSecondCenterData (positivePacketParent parent) U R Bflow Cnext seedTime absolute budget ζ Φ activation →
      OuterClosedSlowVelocityGradient μ U (outerShearSize z (n+1)) parent.flow →
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
        (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
      ∀ {hL : 0 < μ*parent.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsOuterPacketAmplitudeFamily parent Φ CH hL m₀ hn ξ u → OuterMaterialPacketTargetFrame parent Φ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (n+1))))}
        {F F₁ Z Z₁ : ℝ → ℝ} {hist : ℝ}, IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁ →
      OuterPacketRelativeSize D (outerFrameScale z (n+1)) hist →
      ∀ (jetOrder : Option {k : ℕ // 6 ≤ k}),
      OuterPacketFinitePrefix parent window.solves.positiveTime Φ m₀ u D Z R Ecap N jetOrder
        (some (fun Rmean trial => ScheduledPacketExactCorrection window.solves.positiveTime (outerLayerFrequency z (n+1))
          (outerFastScale z n) R Rmean Rexp ε Csolver Bphys γ Cq Dq CflowNew q bLin b N hLin hb trial)) →
      OuterPacketFinitePrefix parent window.solves.positiveTime Φ m₀ u D Z R Ecap N jetOrder
        (some (fun Rmean trial => OuterComparedPacket parent Φ m₀ u D.amplitude R Rmean Rexp Tbudget allowance
          Dq Cnew q N trial (if keepCurvature then some (fun Rcorr flow env =>
            MeasuredPacketEnvelopeOnParent parent Φ Rmean Dq N Rcorr env ∧
            (2 ≤ q → PositivePacketHessianIncrement parent flow))
          else if keepCoefficients then some (fun Rcorr _ env =>
            MeasuredPacketEnvelopeOnParent parent Φ Rmean Dq N Rcorr env) else none))) := by
  intro d₀ k₀ dLow Cnew
  have localStep := eventually_outer_update_at_local_packet_scale q N bLin b hq hN hLin hb
    Cflow Cnext CH Ecap Rexp allowance ε Csolver Bphys γ Cq Dq CflowNew hFlow hNext hEcap hShare
    hγ hFlowNew order keepCoefficients keepCurvature
  filter_upwards [localStep,eventually_ge_atTop outerPacketWindowThreshold] with z pay base
  intro μ U R Bflow seedTime absolute budget ζ Tbudget n parent Φ activation
  have hz : 1 ≤ z := (one_le_two.trans (le_max_left _ _)).trans base
  exact pay base n (initial_scale_le_outerFastScale hz n) (μ := μ) (U := U) (R := R) (Bflow := Bflow)
    (seedTime := seedTime) (absolute := absolute) (budget := budget) (ζ := ζ) (Tbudget := Tbudget)
    (parent := parent) (Φ := Φ) (activation := activation)

end ChaplyginBlowup.Seed
