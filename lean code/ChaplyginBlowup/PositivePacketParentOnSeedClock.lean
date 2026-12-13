import ChaplyginBlowup.FourthPacketNewtonOnCorrectedParent
import ChaplyginBlowup.PositivePacketSeedClockBudgets
import ChaplyginBlowup.PositivePacketFrameOnCorrectedWindow
import ChaplyginBlowup.PositivePacketDerivativeRenewal

/-! A positive physical parent on the original seed clock and its actual
Newton successor. Both cumulative budgets are indexed by the physical layer. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Helmholtz

set_option maxRecDepth 24000 in
/-- The measured input for the next positive packet. The curvature keeps its
signed partial sum, and the spatial radial envelope uses the same seed clock. -/
structure PositivePacketParentOnSeedClock (μ z S K : ℝ) (radial signed : ℕ → ℝ) (j : ℕ) where
  layer : ExactOuterLayer μ z (j+1)
  stop : ℝ
  radius : ℝ
  flowCost : ℝ
  particles : ℝ → Space ≃ₜ Space
  window : OuterParentOnNextWindow layer stop radius flowCost packetNextParentDerivativeCost particles
  clock : μ*stop ≤ S
  radius_floor : 1 ≤ radius
  radius_upper : radius ≤ Real.exp ((outerFastScale z j)^2)
  flow_upper : flowCost ≤ 1+(outerFastScale z j)^2
  activation : PacketActivationTime (outerFastScale z j)
  inverse_time : (μ*layer.target)⁻¹ ≤ outerShearSize z (j+1)
  center : FirstChildSecondCenterData (positivePacketParent layer) stop radius flowCost
    packetNextParentDerivativeCost S (K*outerShearSize z j*outerShearSize z (j+1)) 1 1 particles activation
  velocity : OuterClosedSlowVelocityGradient μ stop (outerShearSize z (j+1)) layer.flow
  curvature : SlowPacketHistoryCurvature μ (μ*stop) S (K*outerShearSize z j*outerShearSize z (j+1))
    (signed (j+1)) layer.flow
  physical : ExactPhysicalPacketCurvature stop (μ^2*(K*outerShearSize z j*outerShearSize z (j+1))) (1/8) layer.flow
  ray : OuterPacketPositiveRayHistory layer S (K*outerShearSize z j*outerShearSize z (j+1)) particles
  radial_envelope : SeedSpatialRadialEnvelope layer.nextPacketStop (ENNReal.ofReal (radial (j+1))) layer.flow
  parity : ∀ t ∈ Icc (0:ℝ) layer.nextPacketStop, ∀ x,
    layer.flow.ρ t (-x) = layer.flow.ρ t x ∧ layer.flow.v t (-x) = -layer.flow.v t x
  geometry : OuterPacketGeometricEstimates layer particles packetNextParentDerivativeCost K
  couplings : OuterPacketCouplingHistory layer

set_option maxRecDepth 18000 in
/-- One Newton correction and all its measurements, for this precise parent,
child, retained order and finite trial. -/
def PositivePacketNewtonSuccessor {μ z S K : ℝ} {radial signed : ℕ → ℝ} {j : ℕ}
    (q N : ℕ) (loss E : ℝ) (parent : PositivePacketParentOnSeedClock μ z S K radial signed j)
    (next : PositivePacketParentOnSeedClock μ z S K radial signed (j+1)) : Prop :=
  let freq := outerLayerFrequency z (j+1)
  ∃ (trial : SpaceTime → SoundState)
    (sol : ClosedSeedNewtonSolution trial parent.layer.nextPacketStop (5/4) next.radius
      (freq^(-(N:ℝ)+loss)) q)
    (step : ExactOuterLayerUpdate q outerPacketVelocityGradientCost
      (outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (j+1)) parent.layer next.layer),
    next.stop = parent.layer.nextPacketStop ∧ next.layer.flow = sol.flow ∧
    next.layer.target = parent.layer.nextPacketTarget ∧
    IsOuterPacketFiniteTrial parent.layer parent.particles parent.window.solves.positiveTime parent.radius E N trial ∧
    PositivePacketHessianIncrement parent.layer next.layer.flow ∧
    |next.layer.coupling/parent.layer.coupling-1| ≤ 22*(outerFrameScale z (j+1)^4)⁻¹ ∧
    (let ν := (volume : Measure ℝ).restrict (Ioi 0)
     eLpNorm step.envelope 1 ν+(ENNReal.ofReal (S/μ))^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤
       ENNReal.ofReal (outerRadialClockCharge (5*(2*(64*Real.exp 6+1)+3)) z (S/μ) (j+1)))

theorem SeedSpatialRadialEnvelope.mono_budget {T : ℝ} {a b : ℝ≥0∞} {f : Flow}
    (envelope : SeedSpatialRadialEnvelope T a f) (larger : a ≤ b) : SeedSpatialRadialEnvelope T b f := by
  obtain ⟨B,m,anti,non,integrable,price,bound⟩ := envelope
  exact ⟨B,m,anti,non,integrable,price.trans larger,bound⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
/-- At one Mach threshold advance a measured positive parent. The radial
increment is paid once at its own prescribed frequency and the signed
Hessian increment is added on the original slow clock. -/
theorem eventually_advance_positive_packet_on_seed_clock
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) {D K δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hCharge : 2*outerPositivePacketHessianCost ≤ K) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {S : ℝ}, S ∈ Icc (0:ℝ) 1 →
      let radial := positivePacketRadialBudget basis bLin bStar hLin μ z S δ
      let signed := positivePacketCurvatureBudget μ z S
      ∀ {j : ℕ} (parent : PositivePacketParentOnSeedClock μ z S K radial signed j)
        {q N : ℕ} {loss Cnew E Rexp allowance : ℝ},
        2 ≤ q → loss+(q:ℝ)+20 ≤ N →
        OuterPacketNewtonAtLayer basis bLin bStar hLin K 1 1 loss Cnew E Rexp allowance q N z j →
        let v := outerFastScale z j
        let u := outerFastScale z (j+1)
        let freq := outerLayerFrequency z (j+1)
        Cnew*(1+Real.log freq) ≤ 1+u^2 →
        Real.exp (Rexp*v^2) ≤ Real.exp (u^2) →
        Real.exp (Rexp*v^2) ≤ Real.exp (u^(3/2:ℝ)/4) →
        ∃ next : PositivePacketParentOnSeedClock μ z S K radial signed (j+1),
          PositivePacketNewtonSuccessor q N loss E parent next := by
  let ζ := (16*(outerPacketHistoryActionCost K+1))⁻¹
  have hζ : 0 < ζ := inv_pos.mpr (mul_pos (by norm_num) (by linarith only [one_le_outerPacketHistoryActionCost K]))
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp grow
  obtain ⟨base,activationScales⟩ := eventually_atTop.1 (eventually_first_child_activation_scales (ζ := 1) zero_lt_one)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),fast.eventually (eventually_ge_atTop (max 3 base)),
    fast.eventually (eventually_outer_positive_activation_remainder (ζ := 1) zero_lt_one outerPacketVelocityGradientCost),
    fast.eventually (eventually_outer_positive_activation_remainder hζ outerPacketVelocityGradientCost),
    eventually_outer_quarter_frequency_pays_mach_inverse hD zero_lt_one,
    eventually_outer_radial_frequency_payments hD 1 0,eventually_closed_slow_velocity_gradient_of_measured_packet hD,
    eventually_positive_packet_geometric_estimates_on_corrected_window hD packetNextParentDerivativeCost_pos.le hK K,
    eventually_positive_packet_seed_clock_budgets basis bLin bStar hLin hD hδ]
    with μ mach large centerAt smallAt quarter radialAt renew makeGeometry budgets
  intro z S time radial signed j parent q N loss Cnew E Rexp allowance
    hq enough solve v u freq payFlow payRadius payQuarter
  have hμ : 0 < μ := mach.1
  have hz : 3 ≤ z := (le_max_left _ _).trans large
  have oneZ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 3).trans hz
  have scales (i : ℕ) := activationScales (outerFastScale z i)
    (((le_max_right _ _).trans large).trans (initial_scale_le_outerFastScale oneZ i))
  have ordered (i : ℕ) : outerShearSize z i ≤ outerShearSize z (i+1) := by
    cases i with
    | zero => exact (scales 0).2.2.1
    | succ k =>
      exact (le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two).trans
        (outer_positive_slow_gradient_scales hz (quarter 0).1 k).1
  have non (i : ℕ) : 0 ≤ outerShearSize z i := by
    cases i with
    | zero => change 0 ≤ (z^4)^1000; positivity
    | succ _ => exact Real.exp_nonneg _
  have atParent := (budgets time (j+1)).2
  have corrected := solve (parent := parent.layer) hμ mach.2 (quarter j).1 parent.clock time.2 parent.radius_floor
    (by rw [one_mul]; exact parent.radius_upper) (by rw [one_mul]; exact parent.flow_upper)
    parent.window parent.center parent.velocity parent.physical
    (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hK (non j)) (non (j+1)))) atParent.1 atParent.2.1
    atParent.2.2.1 parent.radial_envelope parent.parity parent.geometry
  obtain ⟨_,_,_,waveAmp,_,wave,_,geomData,F,F₁,W,W₁,geom,_,data⟩ := corrected
  obtain ⟨coeff,Ψ,g,Rmean,U,Ugrad,paths,oldR,radius,hGrad,orders,price,peak,gRead,P,reflect,second,common,margins,compared⟩ := data
  obtain ⟨Rcorr,child,sol,step,hR,_,meanCorr,_,upper,same,target,normal,amp,_,compression,ratio,_,anti,meas,
    ⟨_,measured,pressure⟩,⟨err,split⟩,Φ,_,_,_,_,window⟩ := compared
  have cut : loss+4 ≤ (N:ℝ) := by linarith only [enough,Nat.cast_nonneg (α := ℝ) q]
  have nested : μ*parent.layer.nextPacketStop ≤ S := (mul_le_mul_of_nonneg_left parent.window.stop_inside.le hμ.le).trans parent.clock
  have nextTime : child.nextPacketStop ≤ S/μ := (le_div_iff₀ hμ).mpr
    ((mul_comm _ μ).trans_le ((mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le).trans nested))
  have charge := MeasuredOuterPacketRadialEnvelope.clock_charge step measured hμ.le mach.2
    (zero_lt_one.trans_le (parent.radius_floor.trans oldR)) (zero_lt_one.trans_le hR) cut
    (radialAt (j+1)).1 meanCorr (upper.trans payQuarter)
    (by simpa only [one_mul] using (radialAt (j+1)).2.1) (S/μ) (div_nonneg time.1 hμ.le)
  have radialStep := spatial_radial_envelope_on_next_packet_window step parent.window.solves
    window.stop_inside nextTime parent.radial_envelope meas anti charge
  have chargeNon : 0 ≤ outerRadialClockCharge (5*(2*(64*Real.exp 6+1)+3)) z (S/μ) (j+1) := by
    unfold outerRadialClockCharge
    positivity [div_nonneg time.1 hμ.le]
  have nextRadial := radialStep.mono_budget
    ((ENNReal.ofReal_add atParent.1 chargeNon).symm.le.trans (ENNReal.ofReal_le_ofReal
      (positivePacketRadialBudget_succ basis bLin bStar hLin μ z S δ (j+1)).symm.le))
  have atNext := (budgets time (j+2)).2
  have strict := sol.strict_state_of_radial_budget window.stop_inside.le atNext.1
    (by linarith only [atNext.2.1,annularDensityThreshold_le_half]) (same ▸ nextRadial)
  have nextGrad := renew parent.window step sol same parent.velocity cut measured
  have doubles := (outer_positive_slow_gradient_scales hz (quarter 0).1 j).1
  have nextSharp := (parent.curvature.renew_positive_hessian (pressure hq) hμ parent.window.stop_inside.le
    hK le_rfl hCharge ((mul_le_mul_of_nonneg_left (ordered j) zero_le_two).trans doubles)).mono_bounds
    le_rfl (positivePacketCurvatureBudget_succ μ z S (j+1)).symm.le
  have slow := nextSharp.mono_bounds le_rfl atNext.2.2.2
  obtain ⟨physical,history⟩ := window.ray_history_on_seed_clock sol same hμ nested slow
  have advance := mul_le_mul_of_nonneg_left (parent.window.advance.le.trans_eq target.symm) hμ.le
  have inverseTime := (inv_anti₀ (mul_pos hμ parent.window.target_pos) advance).trans (parent.inverse_time.trans (ordered (j+1)))
  have floor := (outerSlowWidth_zero_at_fastScale_le (oneZ.trans (initial_scale_le_outerFastScale oneZ j)) 1).trans
    ((parent.activation.property.trans_eq parent.center.2.1.1.symm).trans advance)
  let activation : PacketActivationTime u := ⟨μ*child.target,floor⟩
  obtain ⟨rem,hRem,atParticle⟩ := window.peak_on_activation_particle hμ step
  have hf : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg _) _)
  obtain ⟨negative,small,_⟩ := smallAt hμ step compression rem
    (hRem.trans (Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num)))
  have oneA : 1 ≤ outerShearSize z (j+2) := Real.one_le_exp (sq_nonneg _)
  have material := (history.normalized_forward_amplitude window hμ hK oneA (ordered (j+1)) inverseTime
    nextGrad atParticle (negative.trans_lt (by norm_num))
    (small.trans_eq ((mul_comm ζ (outerShearSize z (j+2))).trans (div_eq_mul_inv _ _).symm))).on_material_particles
    history window hμ step oneA inverseTime
    ((mul_le_mul_of_nonneg_left (window.advance.le.trans (window.target_before_stop.le.trans window.stop_inside.le)) hμ.le).trans (nested.trans time.2))
  have originFlow : OuterCenterParticleFlow μ parent.layer.nextPacketStop parent.layer.flow parent.particles :=
    ⟨parent.window.particles,parent.window.forward,parent.window.inverse,fun t ht => (parent.center.profile_particles.origin t ht).1,parent.ray.2.1⟩
  have frame := geom.next_window_frame_from_physical_shear originFlow hμ step window normal amp err split
  have historyCoupling := parent.couplings.on_successor (child := child) ratio
  obtain ⟨past,start,tip,ratios⟩ := historyCoupling
  have geometry := makeGeometry j step window frame history material parent.velocity parent.curvature
    parent.window.stop_inside.le (ordered j) past start tip ratios
  obtain ⟨origin,gradient⟩ := window.center_on_physical_particles hμ step
  have actualState := same.symm ▸ strict
  have center : FirstChildSecondCenterData (positivePacketParent child) parent.layer.nextPacketStop Rcorr
      (Cnew*(1+Real.log freq)) packetNextParentDerivativeCost S
      (K*outerShearSize z (j+1)*outerShearSize z (j+2)) 1 1 Φ activation :=
    ⟨window.positive_profile_particles hμ slow history,⟨rfl,(scales (j+1)).2.1,(scales (j+1)).2.2.1,
      inverseTime,centerAt hμ step compression⟩,origin,gradient,actualState,
      next_finite_prefix_state_of_parent_margins (scales (j+1)).1 window.solves.positiveTime actualState⟩
  let next : PositivePacketParentOnSeedClock μ z S K radial signed (j+1) :=
    { layer := child, stop := parent.layer.nextPacketStop, radius := Rcorr, flowCost := Cnew*(1+Real.log freq)
      particles := Φ, window := window, clock := nested, radius_floor := hR, radius_upper := upper.trans payRadius
      flow_upper := payFlow, activation := activation, inverse_time := inverseTime, center := center
      velocity := nextGrad, curvature := nextSharp, physical := physical, ray := history, radial_envelope := nextRadial
      parity := fun t ht x => same.symm ▸ sol.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
      geometry := geometry, couplings := ⟨past,start,tip,ratios⟩ }
  refine ⟨next,_,sol,step,rfl,same,target,?_,pressure hq,ratio,charge⟩
  exact ⟨waveAmp,geomData,F,F₁,W,W₁,wave,geom,coeff,Ψ,g,Rmean,U,Ugrad,paths,oldR,radius,hGrad,orders,
    price,peak,gRead,P,reflect,second,common,margins,rfl⟩

end ChaplyginBlowup.Seed
