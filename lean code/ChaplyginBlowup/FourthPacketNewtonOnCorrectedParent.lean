import ChaplyginBlowup.OuterPositiveUpdateFromExactPacket

/-! The finite hierarchy, its literal trial at the prescribed frequency, and
the next Newton solution on a given positive exact parent in §6.5. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev DerivativeWeight Helmholtz

/-- A single material wave supplies the leading term, the finite hierarchy,
the actual Newton solution and its comparison to the specified parent. -/
def CorrectedOuterPacketOnParent {μ z : ℝ} {j : ℕ} (parent : ExactOuterLayer μ z (j+1))
    (Φ : ℝ → Space ≃ₜ Space) (hT : 0 < parent.nextPacketStop)
    (R CH Ecap Dq Cnew Rexp S allowance : ℝ) (q N : ℕ) : Prop :=
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
    (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
  ∃ (hL : 0 < μ*parent.target) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsOuterPacketAmplitudeFamily parent Φ CH hL m₀ hn ξ u ∧ IsOuterPacketPhysicalWave parent Φ m₀ u ∧
    OuterMaterialPacketTargetFrame parent Φ u ∧
    ∃ (D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (j+1)))))
      (F F₁ Z Z₁ : ℝ → ℝ), IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁ ∧
      OuterPacketRelativeSize D (outerFrameScale z (j+1))
        (outerPacketHistoryLabelCost μ z packetNextParentDerivativeCost CH (j+1)) ∧
      OuterPacketFinitePrefix parent hT Φ m₀ u D Z R Ecap N none (some (fun Rmean trial =>
        OuterComparedPacket parent Φ m₀ u D.amplitude R Rmean Rexp (S/μ) allowance Dq Cnew q N trial
          (some (fun Rcorr flow env => MeasuredPacketEnvelopeOnParent parent Φ Rmean Dq N Rcorr env ∧
            (2 ≤ q → PositivePacketHessianIncrement parent flow)))))

/-- The physical inputs and the corrected finite packet at the chosen global
index. The previous physical solution is a parameter of this assertion. -/
def OuterPacketNewtonAtLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (CH Cflow ErOld Dq Cnew Ecap Rexp allowance : ℝ) (q N : ℕ) (z : ℝ) (j : ℕ) : Prop :=
    ∀ {μ U R Bflow S H ζ absPhys d : ℝ} {parent : ExactOuterLayer μ z (j+1)}
      {Φ : ℝ → Space ≃ₜ Space} {act : PacketActivationTime (outerFastScale z j)},
      0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp ((outerFastScale z j)^(3/2:ℝ)/4) →
      μ*U ≤ S → S ≤ 1 → 1 ≤ R → R ≤ Real.exp (ErOld*(outerFastScale z j)^2) →
      Bflow ≤ Cflow*(1+(outerFastScale z j)^2) →
      ∀ (window : OuterParentOnNextWindow parent U R Bflow packetNextParentDerivativeCost Φ),
      FirstChildSecondCenterData (positivePacketParent parent) U R Bflow packetNextParentDerivativeCost S H 1 ζ Φ act →
      OuterClosedSlowVelocityGradient μ U (outerShearSize z (j+1)) parent.flow →
      ExactPhysicalPacketCurvature U absPhys (1/8) parent.flow → 0 ≤ absPhys → 0 ≤ d →
      d ≤ annularDensityThreshold*(1/2)/4 →
      21*d ≤ min (min (secondPacketPrefixRadialTolerance basis bLin hLin) 1) (secondPacketReservedCap_spec basis bLin bStar hLin).choose →
      SeedSpatialRadialEnvelope parent.nextPacketStop (ENNReal.ofReal d) parent.flow →
      (∀ t ∈ Icc (0:ℝ) parent.nextPacketStop, ∀ x,
        parent.flow.ρ t (-x) = parent.flow.ρ t x ∧ parent.flow.v t (-x) = -parent.flow.v t x) →
      OuterPacketGeometricEstimates parent Φ packetNextParentDerivativeCost CH →
      CorrectedOuterPacketOnParent parent Φ window.solves.positiveTime R CH Ecap Dq Cnew Rexp S allowance q N

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
/-- The loss and flow cost are fixed before choosing any cutoff above the
minimum. The order-dependent estimates use the local fast scale. The sole
threshold on the original seed scale controls the physical particle windows. -/
theorem exists_corrected_outer_packet_at_local_scale
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (CH Cflow ErOld : ℝ) (hFlow : 0 ≤ Cflow)
    (hEr : 0 ≤ ErOld) (q : ℕ) (hq : 1 ≤ q) (allowance : ℝ) (share : 0 < allowance) :
    ∃ Dq Cnew : ℝ, ∃ Nmin : ℕ,
      0 < Dq ∧ 1 ≤ Cnew ∧ 6 ≤ Nmin ∧ Dq+(q:ℝ)+20 ≤ Nmin ∧
      ∀ N : ℕ, Nmin ≤ N → ∃ Ecap Rexp : ℝ, 0 < Ecap ∧ 1 ≤ Rexp ∧
      ∀ᶠ threshold : ℝ in atTop,
      ∀ {z : ℝ}, outerPacketWindowThreshold ≤ z → ∀ j : ℕ, threshold ≤ outerFastScale z j →
        OuterPacketNewtonAtLayer basis bLin bStar hLin CH Cflow ErOld Dq Cnew Ecap Rexp allowance q N z j := by
  let ε := (secondPacketReservedCap_spec basis bLin bStar hLin).choose
  have tol := (secondPacketReservedCap_spec basis bLin bStar hLin).choose_spec
  let hNext := packetNextParentDerivativeCost_pos.le
  obtain ⟨Csolver,_,pick⟩ := exists_positive_packet_exact_correction_on_prescribed_prefix basis
    (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (0:ℝ) < 1/32) (zero_le_one : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by norm_num) bLin bStar hLin
    Cflow packetNextParentDerivativeCost (positivePacketProfileHessianCost CH)
    hFlow hNext outerPacketVelocityGradientCost outerPacketVelocityGradientCost_pos.le
  let b := max (q+6) (max (bStar+6) (bLin+10))
  have hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Bphys,γ,_,hγ,Cq,Dq,CflowNew,Nmin,hCq,hNew,loss,hNmin,correct⟩ := pick q
  have hLoss : 0 < Dq := by
    rw [loss]
    exact mul_pos (add_pos zero_lt_one (inv_pos.mpr (Real.log_pos one_lt_two))) (add_pos hCq hγ)
  have six : 6 ≤ Nmin := (le_max_left _ _).trans hNmin
  have minimum : Dq+(q:ℝ)+20 ≤ (Nmin:ℝ) := calc
    _ ≤ (⌈Dq⌉₊:ℝ)+q+20 := by linarith only [Nat.le_ceil Dq]
    _ ≤ _ := by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hNmin) : ⌈Dq⌉₊+q+20 ≤ Nmin)
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
  let Cnew := max CflowNew (dLow*Bphys)
  refine ⟨Dq,Cnew,Nmin,hLoss,hNew.trans (le_max_left _ _),six,minimum,?_⟩
  intro N enough
  have twoN : 2 ≤ N := (by decide : 2 ≤ 6).trans (six.trans enough)
  have order : Dq+(q:ℝ)+20 ≤ (N:ℝ) := minimum.trans (Nat.cast_le.mpr enough)
  obtain ⟨Ecap,hE,prepare⟩ := exists_second_packet_completed_prefix_at_physical_scale basis bLin hLin N twoN
    101 le_rfl Cflow packetNextParentDerivativeCost (positivePacketProfileHessianCost CH) hFlow hNext
  let Er := max ErOld (45*Ecap)
  obtain ⟨Rexp,hRexp,correctAt⟩ := correct enough 101 (Cmajor := 1) (Ecap := Ecap) (Er := Er)
    le_rfl hE.le (hEr.trans (le_max_left _ _)) tol.1 tol.2.1 tol.2.2.1
  let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have hState : 0 ≤ Cstate := by dsimp only [Cstate]; positivity
  obtain ⟨v₀,makeAt⟩ := eventually_atTop.1 prepare
  obtain ⟨v₁,solveAt⟩ := eventually_atTop.1 correctAt
  have compare := eventually_outer_update_at_local_packet_scale q N bLin b hq twoN hLin hb
    Cflow packetNextParentDerivativeCost CH Ecap Rexp allowance ε Csolver Bphys γ Cq Dq CflowNew
    hFlow hNext hE.le share hγ.le hNew order true true
  refine ⟨Ecap,Rexp,hE,hRexp,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_ge_atTop v₀,eventually_ge_atTop v₁,
    eventually_ge_atTop (4*Cstate*Ecap),compare] with threshold hz₃ paid₀ paid₁ paidState admissible
  intro z hGlobal j large μ U R Bflow S H ζ absPhys d parent Φ act hμ hμ₁ mach clock hS hR upper flowCost
    window center velocity physical hAbs hd density tests radial parity geometry
  let v := outerFastScale z j
  have hv : 3 ≤ v := hz₃.trans large
  have smallTime : μ*U ≤ 1 := clock.trans hS
  have stopTime := (mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le).trans clock
  have time : parent.nextPacketStop ≤ μ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using stopTime.trans hS)
  have activation := (mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le).trans stopTime
  have hS₀ : 0 ≤ S := (mul_pos hμ window.target_pos).le.trans activation
  obtain ⟨hL,hn,ξ,u,family,_,_,_,size,_,wave,frame,D,F,F₁,Z,Z₁,geom,relative⟩ := geometry
  obtain ⟨Bg⟩ := window.background.joint
  have rep (t : Icc (0:ℝ) parent.nextPacketStop) : (Bg.value [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => flowSoundField parent.flow (t,x) := by simpa only [sub_zero] using Bg.represents t
  have past : ∀ t ∈ Icc 0 (μ*parent.target), ‖u 0 t‖ ≤
      (secondPacketHistoryLabelCap μ v packetNextParentDerivativeCost (positivePacketProfileHessianCost CH))^34 := by
    rw [show v = outerFastScale z j from rfl,positive_packet_profile_label_cost]
    exact size 0
  have ds : D.s₀⁻¹ ≤ 2*secondPacketHistoryLabelCap μ v packetNextParentDerivativeCost
      (positivePacketProfileHessianCost CH) := by
    rw [show v = outerFastScale z j from rfl,positive_packet_profile_label_cost]
    exact relative.1
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common⟩ :=
    makeAt v (paid₀.trans large) hμ hμ₁ mach window.positive_packet_window center physical
      (by norm_num) hAbs hd density (tests.trans (min_le_left _ _)) hR activation le_rfl center.2.1.1
      time flowCost parity radial Bg.value Bg.valueSpatial rep window.background.sound.some
      window.background.velocity.some family.positive_profile_history past geom.positive_profile_geometry ds
  have mono {a b : ℝ} (h : a ≤ b) : Real.exp (a*v^2) ≤ Real.exp (b*v^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg v))
  have prev : R ≤ Real.exp (Er*v^2) := upper.trans (mono (le_max_left _ _))
  have mean := radius.trans (max_le prev (mono (le_max_right _ _)))
  have literal := center.1.literal_second_packet_reflection hμ window.positive_packet_window
    parity family.positive_profile_history D.amplitude
  let slab := Icc (0:ℝ) parent.nextPacketStop ×ˢ (univ : Set Space)
  have oldOdd (w : SpaceTime) (hw : w ∈ slab) :
      (coeff.V (soundSpaceReflect w),coeff.C (soundSpaceReflect w)) = soundStateReflect (coeff.V w,coeff.C w) := by
    rcases w with ⟨t,x⟩
    have hx : (t,-x) ∈ slab := ⟨hw.1,mem_univ _⟩
    have odd := parity t hw.1 x
    change (coeff.V (t,-x),coeff.C (t,-x)) = (-coeff.V (t,x),coeff.C (t,x))
    simp only [coeff.velocity_agree hw,coeff.velocity_agree hx,coeff.sound_eq hw,coeff.sound_eq hx,
      Function.uncurry_apply_pair,odd.1,odd.2]
  have amp (t : Icc (0:ℝ) parent.nextPacketStop) :=
    And.intro (mul_pos relative.2.2.2.2.1 (gRead t).2.1) (gRead t).2.2.1
  have radialSmall : 7*d ≤ ε/2 := by
    have bound := tests.trans (min_le_right _ _)
    linarith only [bound,tol.1]
  have raw := solveAt v (paid₁.trans large) (child := positivePacketParent parent)
    hμ hμ₁ mach smallTime (hR.trans oldR) prev mean (act.property.trans_eq center.2.1.1.symm) flowCost
    window.positive_packet_window center (fun t x => (velocity ⟨t,t.property.1,t.property.2.trans window.stop_inside.le⟩ x).1)
    physical (by norm_num) radial radialSmall onFlow coeff family.positive_profile_history
    geom.positive_profile_geometry relative.2.1 relative.2.2.1 relative.2.2.2.1 P hGrad orders price peak
    amp common oldOdd (fun w hw => (literal w.1 hw.1 w.2).1) reflect second
  have gate : 4*Cstate*Ucost ≤ Real.log (outerLayerFrequency v 1) := by
    rw [log_second_packet_frequency_eq ((by norm_num : (0:ℝ) ≤ 3).trans hv)]
    calc
      _ ≤ (4*Cstate)*(Ecap*v^2) := mul_le_mul_of_nonneg_left price (mul_nonneg (by norm_num) hState)
      _ = (4*Cstate*Ecap)*v^2 := by ring
      _ ≤ v*v^2 := mul_le_mul_of_nonneg_right (paidState.trans large) (sq_nonneg _)
      _ = _ := by ring
  let ℓ := Real.exp (-8*outerFastScale z (j+1))
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
    (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
  let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
  let trial (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N,
    ((outerLayerFrequency z (j+1))⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph (outerLayerFrequency z (j+1)) φ w))
  have nonnegPeak := (amp ⟨0,le_rfl,window.solves.positiveTime.le⟩).1.le.trans (amp _).2
  have state := center.scheduled_trial_state (Ψ := Ψ) window.positive_packet_window hv (le_refl (2:ℝ))
    coeff (angle := Angle.profile ℓ) (amplitude := a) P twoN nonnegPeak amp (hGrad.trans orders) peak common orders gate
  have margins := (state.2.2.2 (Prod.snd ∘ trial) (Prod.fst ∘ trial) (fun _ _ => rfl)).1
  have corrected : OuterPacketFinitePrefix parent window.solves.positiveTime Φ m₀ u D Z R Ecap N none
      (some (fun Rmean trial => ScheduledPacketExactCorrection window.solves.positiveTime (outerLayerFrequency z (j+1))
        v R Rmean Rexp ε Csolver Bphys γ Cq Dq CflowNew q bLin b N hLin hb trial)) :=
    ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,onFlow,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common,margins,raw⟩
  have paid : μ*(S/μ) ≤ 1 := by
    rw [show μ*(S/μ) = S by field_simp]
    exact hS
  exact ⟨hL,hn,ξ,u,family,wave,frame,D,F,F₁,Z,Z₁,geom,relative,
    admissible hGlobal j large (parent := parent) hμ hμ₁ mach smallTime (div_nonneg hS₀ hμ.le) paid hR flowCost window center velocity
      family frame geom relative none corrected⟩

/-- The quantitative order and cutoff are chosen before the fast scale. The
actual child, its correction, and the next particle window are then obtained
on any specified physical parent satisfying the measured requirements. -/
theorem exists_corrected_outer_packet_on_parent
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (CH Cflow ErOld : ℝ) (hFlow : 0 ≤ Cflow)
    (hEr : 0 ≤ ErOld) (q : ℕ) (hq : 1 ≤ q) (allowance : ℝ) (share : 0 < allowance) :
    ∃ Dq Cnew Ecap Rexp : ℝ, ∃ N : ℕ, Dq+(q:ℝ)+20 ≤ N ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U R Bflow S H ζ absPhys d : ℝ} {j : ℕ} {parent : ExactOuterLayer μ z (j+1)}
      {Φ : ℝ → Space ≃ₜ Space} {act : PacketActivationTime (outerFastScale z j)},
      0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp ((outerFastScale z j)^(3/2:ℝ)/4) →
      μ*U ≤ S → S ≤ 1 → 1 ≤ R → R ≤ Real.exp (ErOld*(outerFastScale z j)^2) →
      Bflow ≤ Cflow*(1+(outerFastScale z j)^2) →
      ∀ (window : OuterParentOnNextWindow parent U R Bflow packetNextParentDerivativeCost Φ),
      FirstChildSecondCenterData (positivePacketParent parent) U R Bflow packetNextParentDerivativeCost S H 1 ζ Φ act →
      OuterClosedSlowVelocityGradient μ U (outerShearSize z (j+1)) parent.flow →
      ExactPhysicalPacketCurvature U absPhys (1/8) parent.flow → 0 ≤ absPhys → 0 ≤ d →
      d ≤ annularDensityThreshold*(1/2)/4 →
      21*d ≤ min (min (secondPacketPrefixRadialTolerance basis bLin hLin) 1) (secondPacketReservedCap_spec basis bLin bStar hLin).choose →
      SeedSpatialRadialEnvelope parent.nextPacketStop (ENNReal.ofReal d) parent.flow →
      (∀ t ∈ Icc (0:ℝ) parent.nextPacketStop, ∀ x,
        parent.flow.ρ t (-x) = parent.flow.ρ t x ∧ parent.flow.v t (-x) = -parent.flow.v t x) →
      OuterPacketGeometricEstimates parent Φ packetNextParentDerivativeCost CH →
      CorrectedOuterPacketOnParent parent Φ window.solves.positiveTime R CH Ecap Dq Cnew Rexp S allowance q N := by
  obtain ⟨Dq,Cnew,N,_,_,_,order,fixed⟩ := exists_corrected_outer_packet_at_local_scale
    basis bLin bStar hLin CH Cflow ErOld hFlow hEr q hq allowance share
  obtain ⟨Ecap,Rexp,_,_,atLayer⟩ := fixed N le_rfl
  refine ⟨Dq,Cnew,Ecap,Rexp,N,order,?_⟩
  filter_upwards [atLayer,eventually_ge_atTop outerPacketWindowThreshold] with z localStep base
  intro μ U R Bflow S H ζ absPhys d j parent Φ act
  have hz : 1 ≤ z := (one_le_two.trans (le_max_left _ _)).trans base
  exact localStep base j (initial_scale_le_outerFastScale hz j) (μ := μ) (U := U) (R := R) (Bflow := Bflow)
    (S := S) (H := H) (ζ := ζ) (absPhys := absPhys) (d := d) (parent := parent) (Φ := Φ) (act := act)

/-- Identify the trial with the literal finite sum on this parent's particle
phase, using the background representatives of its own physical flow. -/
def IsOuterPacketFiniteTrial {μ z : ℝ} {j : ℕ} (parent : ExactOuterLayer μ z (j+1))
    (Φ : ℝ → Space ≃ₜ Space) (hT : 0 < parent.nextPacketStop) (R Ecap : ℝ) (N : ℕ)
    (trial : SpaceTime → SoundState) : Prop :=
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
    (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
  ∃ (u : Space → ℝ → Space)
    (D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (j+1)))))
    (F F₁ Z Z₁ : ℝ → ℝ), IsOuterPacketPhysicalWave parent Φ m₀ u ∧
    IsOuterPacketForwardGeometry parent Φ u D F F₁ Z Z₁ ∧
    OuterPacketFinitePrefix parent hT Φ m₀ u D Z R Ecap N none (some (fun _ field => field = trial))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
/-- Extract the corrected flow, the exact comparison on the old times, and
the next physical particle window from the same finite-trial construction. -/
theorem CorrectedOuterPacketOnParent.exact_update
    {μ z : ℝ} {j : ℕ} {parent : ExactOuterLayer μ z (j+1)} {Φ : ℝ → Space ≃ₜ Space}
    {hT : 0 < parent.nextPacketStop} {R CH Ecap Dq Cnew Rexp S allowance : ℝ} {q N : ℕ}
    (built : CorrectedOuterPacketOnParent parent Φ hT R CH Ecap Dq Cnew Rexp S allowance q N) :
    let freq := outerLayerFrequency z (j+1)
    let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (j+1)
    ∃ (trial : SpaceTime → SoundState) (Rcorr : ℝ) (child : ExactOuterLayer μ z (j+2))
      (sol : ClosedSeedNewtonSolution trial parent.nextPacketStop (5/4) Rcorr (freq^(-(N:ℝ)+Dq)) q)
      (step : ExactOuterLayerUpdate q outerPacketVelocityGradientCost cost parent child)
      (Φnew : ℝ → Space ≃ₜ Space), IsOuterPacketFiniteTrial parent Φ hT R Ecap N trial ∧
      child.flow = sol.flow ∧ child.target = parent.nextPacketTarget ∧
      1 ≤ Rcorr ∧ R ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*(outerFastScale z j)^2) ∧
      AntitoneOn step.envelope (Ioi 0) ∧ Measurable step.envelope ∧
      (let ν := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm step.envelope 1 ν+(ENNReal.ofReal (S/μ))^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤
         ENNReal.ofReal (allowance*μ^2)) ∧
      (2 ≤ q → PositivePacketHessianIncrement parent child.flow) ∧
      OuterParentOnNextWindow child parent.nextPacketStop Rcorr (Cnew*(1+Real.log freq)) packetNextParentDerivativeCost Φnew := by
  intro freq cost
  obtain ⟨_,_,_,u,_,wave,_,D,F,F₁,Z,Z₁,geom,_,profiles⟩ := built
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,eq,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common,margins,compared⟩ := profiles
  obtain ⟨Rcorr,child,sol,step,hR,old,_,_,cap,same,target,_,_,_,_,_,_,anti,meas,⟨moments,_,curv⟩,_,
    Φnew,_,_,_,_,window⟩ := compared
  refine ⟨_,Rcorr,child,sol,step,Φnew,?_,same,target,hR,old,cap,anti,meas,moments,curv,window⟩
  exact ⟨u,D,F,F₁,Z,Z₁,wave,geom,coeff,Ψ,g,Rmean,Ucost,Ugrad,eq,oldR,radius,hGrad,orders,price,
    peak,gRead,P,reflect,second,common,margins,rfl⟩

end ChaplyginBlowup.Seed
