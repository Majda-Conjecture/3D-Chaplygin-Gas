import ChaplyginBlowup.ThirdPacketParentBounds
import ChaplyginBlowup.OuterPacketCutoffOnMaterialPhase
import ChaplyginBlowup.OuterPacketPhysicalSupportRadius

/-! The third packet's normalized history amplitude, material phase and literal
cutoff on the very same second Newton solution selected from the manuscript seed. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- At activation, Lu's measured Eulerian matrix is the slow gradient
on the center particle of this update's actual child. -/
theorem OuterParentOnNextWindow.peak_on_activation_particle
    {μ z R Bflow Cnext B cost : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow child parent.nextPacketStop R Bflow Cnext Φ)
    (hμ : 0 < μ) (step : ExactOuterLayerUpdate q B cost parent child) :
    ∃ E : Space →L[ℝ] Space, ‖E‖ ≤ (outerLayerFrequency z n)^(-(1/4):ℝ) ∧
      ∀ e, slowParticleVelocityGradient μ child.flow Φ (μ*child.target,0) e =
        (outerShearSize z (n+1)*⟪child.normal,e⟫_ℝ) • child.amplitudeDirection+(child.parentGradient+E) e := by
  obtain ⟨E,_,small,split⟩ := step.peak
  have atL : μ*child.target ∈ Icc (0:ℝ) (μ*child.nextPacketStop) :=
    ⟨(mul_pos hμ window.target_pos).le,mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le⟩
  have actual := (window.center_on_physical_particles hμ step).2 _ atL
  rw [mul_div_cancel_left₀ _ hμ.ne',split,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul] at actual
  refine ⟨E,small,fun e => ?_⟩
  rw [actual]
  simp only [add_apply,smul_apply,smulRight_apply,innerSL_apply_apply,smul_smul]
  abel

/-- Measurements on the actual second Newton solution at a specified cutoff
for the third packet's material amplitude. -/
def SecondNewtonMaterialPacket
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
  ∃ (old : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
    (R : ℝ) (Z : SpaceTime → SoundState)
    (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
    (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
    old.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) old.flow ∧
    first.parentGradient = μ⁻¹ • fderiv ℝ (old.flow.v first.target) 0 ∧
    (if keepTrial then next.flow = correction.flow ∧ SecondNewtonFiniteTrialOnFirstParent first N₂ R profileCost Z ∧
      ∃ Rfirst : ℝ, Rfirst ≤ R ∧ FixedOrderFirstNewtonOnSeed q₁ bLin old first Rfirst ∧
        FirstPacketInitialHistoryAtOrder q₁ (outerLayerFrequency z 0) old.flow first.flow ∧
        FirstPacketStateIncrementOnSeed old.flow first.flow ((outerSlowWidth z 0+6*outerSlowWidth z 1)/μ) μ
      else next.flow = correction.flow) ∧ next.target = first.nextPacketTarget ∧
    next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
    OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
    SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
    SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
    OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
    ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
    OuterPacketPositiveRayHistory next seedTime absolute Φ ∧
    μ*first.nextPacketStop ≤ seedTime ∧ seedTime ≤ 1 ∧ (μ*next.target)⁻¹ ≤ outerShearSize z 2 ∧
    (∀ τ ∈ Icc (0:ℝ) (μ*first.nextPacketStop),
      ‖μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 ∧
      ‖slowPressureSpatialHessian μ first.flow (τ,0)‖ ≤ CH*outerShearSize z 0*outerShearSize z 1) ∧
    OuterPacketPhysicalSupportRadius next Φ ∧
    let wave := OuterPacketMaterialAmplitude next Φ packetNextParentDerivativeCost CH₂
    if retainParent then ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R ∧ wave else wave

/-- Both finite cutoffs precede Mach. The second correction and its
actual parent supply the measured label bounds, the material phase,
the closed smooth leading amplitude and its transported support. With
`retainParent := true`, both low-order tests and the activation clock are
available for the finite hierarchy on these same particles. -/
theorem exists_actual_third_packet_material_amplitude_at_cutoff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (retainParent : Bool := false) (keepSeedState : Bool := false)
    (keepTrial : Bool := true) :
    ∃ (cap : Ioc (0:ℝ) 1) (L Dinit CH : ℝ), 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
      ∀ q₂ : ℕ, 2 ≤ q₂ → ∃ (Dq₂ CflowNew : ℝ) (Nmin₂ : ℕ), 1 ≤ CflowNew ∧
        max 6 (max ⌈Dq₂⌉₊ (⌈Dq₂⌉₊+q₂+20)) ≤ Nmin₂ ∧
        ∀ N₂ : ℕ, Nmin₂ ≤ N₂ → ∃ profileCost : ℝ, 1 ≤ profileCost ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
          SecondNewtonMaterialPacket basis bLin bStar hLin s η δ L Dinit CH Dq₂ CflowNew profileCost cap q₁ q₂ N₂ μ retainParent keepSeedState keepTrial := by
  let cap := secondPacketReservedCap basis bLin bStar hLin
  have tests := (secondPacketReservedCap_spec basis bLin bStar hLin).choose_spec.2.2.2
  obtain ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin₁,_,_,_,_,_,_,_,_,
    Cmajor,L,Dinit,Ch,Cflow,Dparent,E₀,Cprofile,_,hL,hInit,hCh,_,_,_,_,build⟩ :=
    actual_first_to_second_outer_layer_update_at_reserved_cap basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
      (readout := .parentWithTrial) (keepSeedState := keepSeedState)
  let C := max Ch 96
  let CH := C+2*C*(64*Real.exp 6+1)+3
  have hC : 0 ≤ C := hCh.le.trans (le_max_left _ _)
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  let ζ := (16*(outerPacketHistoryActionCost (CH+outerPacketHessianCost)+1))⁻¹
  have hζ : 0 < ζ := inv_pos.mpr (mul_pos (by norm_num) (by linarith only [one_le_outerPacketHistoryActionCost (CH+outerPacketHessianCost)]))
  have hRm : 0 < s+11+s/η := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cnew,Nmin₂,hNew,order,pick⟩ := build q₂ ((by decide : 1 ≤ 2).trans hq₂)
  refine ⟨Dq₂,Cnew,Nmin₂,hNew,order,?_⟩
  intro N₂ cutoff
  obtain ⟨Rexp,oneCost,useFirst⟩ := pick N₂ cutoff
  refine ⟨Rexp,oneCost,?_⟩
  filter_upwards [useFirst Nmin₁ le_rfl,fast.eventually (eventually_ge_atTop (3:ℝ)),
    eventually_second_packet_activation_remainder_at_mach hMach hζ (64*Real.exp 6+3),
    fast.eventually (eventually_outer_packet_distortion_cost (zero_le_one.trans hNew)),
    eventually_second_packet_radial_increment_le cap δ,
    fast.eventually ((tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).eventually (eventually_ge_atTop Rexp))]
    with μ selected hz paid distortion increment radiusExponent
  unfold SecondNewtonMaterialPacket
  intro Rm X z seedTime CH₂ absolute freq cost
  obtain ⟨⟨first,R,firstData,update⟩,_⟩ := selected
  obtain ⟨hμ,old,ray₀,hf₀,hR₀,_,seed,initial,target₀,height₀,cert,window,_,firstCenter,firstGradient,_,oldRadial,_,hμ₁,hX,_,hSeed,_,_,firstInitial⟩ := firstData.1
  obtain ⟨Rcorr,Z,next,correction,step,hRcorr,firstRadius,_,radiusCap,same,target,_,_,anti,meas,price,
    Φ,_,_,_,⟨_,slab,center,gradient,curvature⟩,literal⟩ := update
  have clock := window.2.2.2.2.2.1.le.trans (div_le_div_of_nonneg_right hSeed hμ.le)
  have time : μ*first.nextPacketStop ≤ seedTime := by rw [mul_comm]; exact (le_div_iff₀ hμ).mp clock
  have radial := spatial_radial_envelope_on_next_packet_window step window.2.2.2.2.2.2.1 slab.stop_inside
    (slab.stop_inside.le.trans clock) oldRadial meas anti price
  have control := curvature hq₂
  obtain ⟨physical,history⟩ := slab.ray_history_on_seed_clock correction same hμ time control.history
  obtain ⟨firstClock,oneOld,oldOrder,firstTime,_⟩ := firstCenter.2.1
  have oneZ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 3).trans hz
  have grows : outerShearSize z 1 ≤ outerShearSize z 2 :=
    Real.exp_le_exp.mpr (le_self_pow₀ oneZ (by decide : (2:ℕ) ≠ 0))
  have targetOrder : μ*first.target ≤ μ*next.target :=
    mul_le_mul_of_nonneg_left (window.2.1.le.trans_eq target.symm) hμ.le
  have timeInv := (inv_anti₀ (mul_pos hμ window.1) targetOrder).trans (firstTime.trans grows)
  have hf : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg z) _)
  obtain ⟨E,hE,shear⟩ := slab.peak_on_activation_particle hμ step
  obtain ⟨negative,small,_⟩ := paid step center E (hE.trans (Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num)))
  have amplitude := history.normalized_forward_amplitude slab hμ (add_nonneg hCH outerPacketHessianCost_pos.le)
    ((oneOld.trans oldOrder).trans grows) grows timeInv gradient shear (negative.trans_lt (by norm_num))
    (small.trans_eq ((mul_comm ζ (outerShearSize z 2)).trans (div_eq_mul_inv _ _).symm))
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have seedSmall : seedTime ≤ 1 := by
    change 6*X^(-(498:ℝ)) ≤ 1
    rw [Real.rpow_neg (zero_le_one.trans hx),Real.rpow_ofNat,← div_eq_mul_inv]
    exact (div_le_one (pow_pos (zero_lt_one.trans_le hx) _)).mpr
      (((by norm_num : (6:ℝ) ≤ 12000).trans hX).trans (le_self_pow₀ hx (by decide : (498:ℕ) ≠ 0)))
  have inSlab := slab.advance.le.trans (slab.target_before_stop.le.trans slab.stop_inside.le)
  have past := (mul_le_mul_of_nonneg_left inSlab hμ.le).trans (time.trans seedSmall)
  have wave := amplitude.on_material_particles history slab hμ step ((oneOld.trans oldOrder).trans grows) timeInv past
  have support := slab.physical_support_radius (fun t ht => ((slab.center_on_physical_particles hμ step).1 t ht).1)
    (sq_nonneg (z^2)) (distortion 1)
  have cover : μ*first.nextPacketStop ≤ outerSlowWidth z 0+6*outerSlowWidth z 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp window.2.2.2.2.2.1.le
  have parentBounds : ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime Rcorr := by
    refine ⟨center.coupling_steps,rfl,firstClock,?_,timeInv,hμ₁,seedSmall,hRcorr,?_,?_⟩
    · exact outer_positive_activation_floor oneZ hμ.le firstClock (window.2.1.le.trans_eq target.symm) 1
    · apply radiusCap.trans (Real.exp_le_exp.mpr ?_)
      change Rexp*z^2 ≤ (z^2)^2
      rw [pow_two (z^2)]
      exact mul_le_mul_of_nonneg_right radiusExponent (sq_nonneg z)
    · exact correction.second_packet_radial_state same slab.stop_inside.le hδ.le increment tests radial
  obtain ⟨_,_,_,firstHessian⟩ := firstData.2
  refine ⟨old,first,next,Rcorr,Z,correction,step,Φ,seed,initial,cert.2.2.1,?_,target,step.parentAtTarget,
    anti,slab,radial,center,control,gradient,physical,history,time,seedSmall,timeInv,?_,support,?_⟩
  · cases keepTrial with
    | false => exact same
    | true => exact ⟨same,literal,R,firstRadius,
        ⟨hμ,_,ray₀,hf₀,hR₀,_,_,Nmin₁,_,_,_,_,_,_,_,_,_,_,_,_,target₀,height₀,cert⟩,firstInitial⟩
  · intro τ ht
    let r : Icc (0:ℝ) (outerSlowWidth z 0+6*outerSlowWidth z 1) := ⟨τ,ht.1,ht.2.trans cover⟩
    exact ⟨(firstGradient.1 r 0).1,(firstHessian r 0).1⟩
  · cases retainParent with
    | false => exact wave
    | true => exact ⟨parentBounds,wave⟩

/-- The previously selected minimum cutoff is an admissible choice. -/
theorem exists_actual_third_packet_material_amplitude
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
      ∃ (old : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
        old.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) old.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (old.flow.v first.target) 0 ∧
        next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
        OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
        SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
        SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
        OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
        ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
        OuterPacketPositiveRayHistory next seedTime absolute Φ ∧
        μ*first.nextPacketStop ≤ seedTime ∧ seedTime ≤ 1 ∧ (μ*next.target)⁻¹ ≤ outerShearSize z 2 ∧
        (∀ τ ∈ Icc (0:ℝ) (μ*first.nextPacketStop),
          ‖μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 ∧
          ‖slowPressureSpatialHessian μ first.flow (τ,0)‖ ≤ CH*outerShearSize z 0*outerShearSize z 1) ∧
        OuterPacketPhysicalSupportRadius next Φ ∧
        let wave := OuterPacketMaterialAmplitude next Φ packetNextParentDerivativeCost CH₂
        if retainParent then ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R ∧ wave else wave := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ := exists_actual_third_packet_material_amplitude_at_cutoff
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ retainParent keepSeedState false
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro p hp
  obtain ⟨Dq,Cflow,Nmin,_,_,atCutoff⟩ := choose p hp
  obtain ⟨_,_,packet⟩ := atCutoff Nmin le_rfl
  exact ⟨Dq,Cflow,Nmin,packet⟩

/-- Select both finite cutoffs before Mach. One seed, first child and
second Newton solution supply all estimates and the normalized third
amplitude on every particle, up to and including the next time face. -/
theorem exists_actual_third_packet_normalized_amplitude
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
      ∃ (old : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
        old.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (old.flow.v first.target) 0 ∧
        next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧ AntitoneOn step.envelope (Ioi 0) ∧
        OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
        SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow ∧
        SecondPacketExactCenterOnRay first next ∧ SecondPacketSeedClockCurvature seedTime CH first next ∧
        OuterClosedSlowVelocityGradient μ first.nextPacketStop (outerShearSize z 2) next.flow ∧
        ExactPhysicalPacketCurvature first.nextPacketStop (μ^2*absolute) (1/8) next.flow ∧
        OuterPacketPositiveRayHistory next seedTime absolute Φ ∧ OuterPacketNormalizedAmplitude next Φ CH₂ := by
  obtain ⟨cap,L,Dinit,CH,hL,hInit,hCH,choose⟩ := exists_actual_third_packet_material_amplitude
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  refine ⟨cap,L,Dinit,CH,hL,hInit,hCH,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq,Cnew,N,build⟩ := choose q₂ hq₂
  refine ⟨Dq,Cnew,N,?_⟩
  filter_upwards [build] with μ actual
  intro Rm X z seedTime CH₂ absolute freq cost
  obtain ⟨old,first,next,R,Z,correction,step,Φ,seed,initial,oldGrad,same,target,newGrad,anti,
    window,radial,center,curvature,gradient,physical,history,_,_,_,_,_,wave⟩ := actual
  exact ⟨old,first,next,R,Z,correction,step,Φ,seed,initial,oldGrad,same,target,newGrad,anti,
    window,radial,center,curvature,gradient,physical,history,wave.normalized⟩

end ChaplyginBlowup.Seed
