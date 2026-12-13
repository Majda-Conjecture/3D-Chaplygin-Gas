import ChaplyginBlowup.FourthPacketParentBounds
import ChaplyginBlowup.PositivePacketFrameOnCorrectedWindow
import ChaplyginBlowup.PositivePacketDerivativeRenewal
import ChaplyginBlowup.ActualSecondToThirdOuterLayerUpdate

/-! The pressure, moving frame and radial background of the fourth packet on
the third physical Newton solution. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 23000 in
set_option maxHeartbeats 52000000 in
/-- On the third exact Newton solution, construct the closed moving frame and
fourth packet geometry. For each pair of retained orders the physical flow
cost precedes both the radial allowance and Mach. The same parent retains
both radial inverse tolerances and the signed compression at activation. -/
theorem exists_actual_fourth_packet_parent
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (keepSeedState : Bool := false) :
    ∃ L Dinit CH : ℝ, 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
    ∀ q₂ q₃ : ℕ, 2 ≤ q₂ → 2 ≤ q₃ → ∃ Cflow : ℝ, 1 ≤ Cflow ∧ ∀ {allowance : ℝ}, 0 < allowance →
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/((s+11+s/η)*L))
      let z := X^(1/4:ℝ)
      let S := 6*X^(-(498:ℝ))
      let C := 5*(2*(64*Real.exp 6+1)+3)
      let absolute := (CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
        outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
        (second : ExactOuterLayer μ z 2) (third : ExactOuterLayer μ z 3)
        (Z₂ Z₃ : SpaceTime → SoundState) (R₂ R₃ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
        (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((outerLayerFrequency z 1)^(-(N₂:ℝ)+D₂)) q₂)
        (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) R₃ ((outerLayerFrequency z 2)^(-(N₃:ℝ)+D₃)) q₃)
        (step₃ : ExactOuterLayerUpdate q₃ outerPacketVelocityGradientCost (outerLayerRadialCost C z 2) second third)
        (Bflow : ℝ) (Φ₃ : ℝ → Space ≃ₜ Space),
        0 < μ ∧ seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (S/μ) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        Nonempty (ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first second) ∧
        second.flow = sol₂.flow ∧ third.flow = sol₃.flow ∧ third.target = second.nextPacketTarget ∧
        μ*first.nextPacketStop ≤ S ∧ second.nextPacketStop ≤ first.nextPacketStop ∧
        Summable (outerPositivePacketHessianCharge μ z) ∧ (∑' j,outerPositivePacketHessianCharge μ z j) < min allowance (1/2) ∧
        SecondPacketSeedClockCurvature S CH first second ∧ ThirdPacketSeedClockCurvature S CH second third.flow ∧
        ClosedPacketRadialEstimate second third.flow step₃.envelope ∧
        OuterParentOnNextWindow third second.nextPacketStop R₃ Bflow packetNextParentDerivativeCost Φ₃ ∧
        ExactPhysicalPacketCurvature second.nextPacketStop (μ^2*absolute) (1/8) third.flow ∧
        OuterPacketPositiveRayHistory third S absolute Φ₃ ∧
        let K := outerPositiveHistoryHessianCap CH
        let H := K*outerShearSize z 2*outerShearSize z 3
        OuterPacketPhysicalSupportRadius third Φ₃ ∧
        OuterClosedSlowVelocityGradient μ second.nextPacketStop (outerShearSize z 3) third.flow ∧
        SlowPacketHistoryCurvature μ (μ*second.nextPacketStop) S H 1 third.flow ∧
        OuterPacketPositiveRayHistory third S H Φ₃ ∧
        OuterPacketMaterialAmplitude third Φ₃ packetNextParentDerivativeCost K ∧
        OuterPreviousFrameOnClosedWindow second third ∧
        OuterPacketGeometricEstimates third Φ₃ packetNextParentDerivativeCost K ∧
        FourthPacketParentBounds basis bLin bStar hLin second third δ allowance S R₃ ∧
        Bflow = Cflow*(1+Real.log (outerLayerFrequency z 2)) ∧
        ⟪third.normal,third.parentGradient third.normal⟫_ℝ ≤ -(40*(μ*third.target-μ*second.target))⁻¹ := by
  obtain ⟨cap,L,Dinit,CH,hL,hi,hCH,pick⟩ := exists_actual_second_to_third_outer_layer_update
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ (keepCurvature := true) (keepSeedState := keepSeedState)
  have hD := mul_pos (add_pos (by linarith only [hs] : 0 < s+11) (div_pos (by linarith only [hs] : 0 < s) hη))
    (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  let K := outerPositiveHistoryHessianCap CH
  have oldCap : CH+outerPacketHessianCost ≤ K := le_max_left _ _
  have chargeCap : 2*outerPositivePacketHessianCost ≤ K := le_max_right _ _
  have hK := (add_nonneg hCH outerPacketHessianCost_pos.le).trans oldCap
  let ζ := (16*(outerPacketHistoryActionCost K+1))⁻¹
  have hζ : 0 < ζ := inv_pos.mpr (mul_pos (by norm_num) (by linarith only [one_le_outerPacketHistoryActionCost K]))
  refine ⟨L,Dinit,CH,hL,hi,hCH,?_⟩
  intro q₂ q₃ hq₂ hq₃
  obtain ⟨D₂,Cflow,N₂,choose⟩ := pick q₂ hq₂
  obtain ⟨B,γ,Cq,D₃,Cnew,Nmin,_,_,_,hNew,_,order,pay⟩ := choose q₃ (one_le_two.trans hq₃)
  obtain ⟨E,Rexp,_,_,build⟩ := pay Nmin le_rfl 101 le_rfl
  refine ⟨Cnew,hNew,?_⟩
  intro allowance share
  have cut : D₃+4 ≤ (Nmin:ℝ) := calc
    _ ≤ (⌈D₃⌉₊:ℝ)+q₃+20 := by linarith only [Nat.le_ceil D₃,(Nat.cast_nonneg q₃ : (0:ℝ) ≤ q₃)]
    _ ≤ _ := by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans order) : ⌈D₃⌉₊+q₃+20 ≤ Nmin)
  filter_upwards [build share,fast.eventually (eventually_outer_packet_distortion_cost (zero_le_one.trans hNew)),
    eventually_closed_slow_velocity_gradient_of_measured_packet hD,
    fast.eventually (eventually_ge_atTop (3:ℝ)),eventually_outer_quarter_frequency_pays_mach_inverse hD zero_lt_one,
    fast.eventually (eventually_outer_positive_activation_remainder hζ outerPacketVelocityGradientCost),
    fast.eventually (eventually_ge_atTop Rexp),
    eventually_second_packet_radial_increment_le cap (δ+allowance),
    eventually_positive_packet_geometric_estimates_on_corrected_window hD
      packetNextParentDerivativeCost_pos.le (add_nonneg hCH outerPacketHessianCost_pos.le) K]
    with μ chosen distortion renewal large scale signedAt oldRadius increment geometer
  intro X z S C absolute
  obtain ⟨seed,first,second,R₂,Z₂,sol₂,step₂,Φ,window,bounds,hμ,hseed,init,g₁,same₂,_,_,_,clock,
    pressure₂,_,velocity₂,secondRay,_,_,hτ,hn,ξ,u,family,wave,frame,D,F,F₁,Z,Z₁,geom,relative,profiles⟩ := chosen
  obtain ⟨coeff,Ψ,g,Rmean,Ucost,Ugrad,_,_,_,_,_,_,_,_,P,_,_,_,_,compared⟩ := profiles
  obtain ⟨R₃,third,sol₃,step₃,hR₃,_,_,_,radiusCap,same₃,target,normal₃,dir₃,_,compression,ratio₃,_,anti₃,meas₃,
    ⟨mixed,envelope,radial,measured⟩,⟨err,split₃⟩,
    Φ₃,v₃,u₃,agree,weighted,slab⟩ := compared
  have pressure₃ := measured hq₃
  have seedClock := (mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le).trans clock.1
  obtain ⟨physical,history⟩ := slab.ray_history_on_seed_clock sol₃ same₃ hμ seedClock pressure₃.history
  have support := slab.physical_support_radius (fun t ht => ((slab.center_on_physical_particles hμ step₃).1 t ht).1)
    (sq_nonneg _) (distortion 2)
  refine ⟨seed,first,second,third,Z₂,_,R₂,R₃,D₂,D₃,N₂,Nmin,sol₂,sol₃,step₃,_,Φ₃,hμ,hseed,init,g₁,⟨step₂⟩,
    same₂,same₃,target,clock.1,window.stop_inside.le,clock.2.2.1,clock.2.2.2,pressure₂,pressure₃,radial,slab,physical,history,?_⟩
  have velocity := renewal window step₃ sol₃ same₃ velocity₂ cut envelope
  have hz : 3 ≤ z := large
  have oneZ := (by norm_num : (1:ℝ) ≤ 3).trans hz
  have a₁₂ : outerShearSize z 1 ≤ outerShearSize z 2 :=
    Real.exp_le_exp.mpr (le_self_pow₀ oneZ (by decide : (2:ℕ) ≠ 0))
  have twice : 2*outerShearSize z 2 ≤ outerShearSize z 3 := (outer_positive_slow_gradient_scales hz (scale 0).1 1).1
  have a₂₃ : outerShearSize z 2 ≤ outerShearSize z 3 :=
    (le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two).trans twice
  have beyond := (mul_le_mul_of_nonneg_left a₁₂ zero_le_two).trans twice
  have absLe := positive_packet_absolute_hessian_step_le (n := 1) hK oldCap chargeCap beyond
  have slow := pressure₃.history.mono_bounds absLe le_rfl
  have newRay := (slab.ray_history_on_seed_clock sol₃ same₃ hμ seedClock slow).2
  have advance := mul_le_mul_of_nonneg_left (window.advance.le.trans_eq target.symm) hμ.le
  have inverseTime := (inv_anti₀ (mul_pos hμ window.target_pos) advance).trans (bounds.inverse_activation.trans a₂₃)
  obtain ⟨E,hE,atParticle⟩ := slab.peak_on_activation_particle hμ step₃
  have fone : 1 ≤ outerLayerFrequency z 2 := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg _) _)
  obtain ⟨negative,small,_⟩ := signedAt hμ step₃ compression E
    (hE.trans (Real.rpow_le_one_of_one_le_of_nonpos fone (by norm_num)))
  have oneA := (Real.one_le_exp (sq_nonneg z)).trans a₂₃
  have amplitude := newRay.normalized_forward_amplitude slab hμ hK oneA a₂₃ inverseTime velocity atParticle
    (negative.trans_lt (by norm_num))
    (small.trans_eq ((mul_comm ζ (outerShearSize z 3)).trans (div_eq_mul_inv _ _).symm))
  have inside := slab.advance.le.trans (slab.target_before_stop.le.trans slab.stop_inside.le)
  have past := (mul_le_mul_of_nonneg_left inside hμ.le).trans (seedClock.trans bounds.seed_time_le_one)
  have material := amplitude.on_material_particles newRay slab hμ step₃ oneA inverseTime past
  have particles : OuterCenterParticleFlow μ second.nextPacketStop second.flow Φ :=
    ⟨window.particles,window.forward,window.inverse,
      fun t ht => ((window.center_on_physical_particles hμ step₂).1 t ht).1,secondRay.2.1⟩
  have frame₄ := geom.next_window_frame_from_physical_shear particles hμ step₃ slab normal₃ dir₃ err split₃
  let couplings : Fin 4 → ℝ := ![1,first.coupling,second.coupling,third.coupling]
  have ratios (i : Fin 3) : |couplings i.succ/couplings i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹ := by
    fin_cases i
    · change |first.coupling/1-1| ≤ _
      rw [div_one]
      exact bounds.coupling_steps.1
    · exact bounds.coupling_steps.2
    · exact ratio₃
  have geometry₄ := geometer 1 step₃ slab frame₄ newRay material velocity₂ pressure₂.history
    window.stop_inside.le a₁₂ couplings rfl rfl ratios
  have radiusUpper : R₃ ≤ Real.exp ((outerFastScale z 2)^2) := by
    apply radiusCap.trans (Real.exp_le_exp.mpr ?_)
    change Rexp*outerFastScale z 2 ≤ (outerFastScale z 2)^2
    rw [pow_two (outerFastScale z 2)]
    exact mul_le_mul_of_nonneg_right (oldRadius.trans (initial_scale_le_outerFastScale oneZ 2)) (sq_nonneg _)
  have parent₄ := bounds.on_fourth_window hμ hδ.le share.le oneZ window step₃ slab sol₃ same₃
    clock.1 increment hR₃ radiusUpper inverseTime ⟨couplings,rfl,rfl,ratios⟩ meas₃ anti₃ mixed
  exact ⟨support,velocity,slow,newRay,material,frame₄,geometry₄,parent₄,rfl,compression⟩

set_option maxRecDepth 23000 in
set_option maxHeartbeats 52000000 in
/-- From the manuscript seed, on the same two Newton solutions as the second
and third updates, with the full pressure Hessian and radial array at time
`second.nextPacketStop` as well as throughout the slab. Its measured curvature
constructs the one-ended ray history and support on the actual next particle map.
With `keepMaterial`, it supplies the uniform derivative bounds and the next
transported phase, normalized amplitude and moving cutoff on that very map. -/
theorem exists_actual_third_pressure_on_seed_clock
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (keepMaterial : Bool := false) :
    ∃ L Dinit CH : ℝ, 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ CH ∧
    ∀ q₂ q₃ : ℕ, 2 ≤ q₂ → 2 ≤ q₃ → ∀ {allowance : ℝ}, 0 < allowance →
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/((s+11+s/η)*L))
      let z := X^(1/4:ℝ)
      let S := 6*X^(-(498:ℝ))
      let C := 5*(2*(64*Real.exp 6+1)+3)
      let absolute := (CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
        outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
        (second : ExactOuterLayer μ z 2) (third : ExactOuterLayer μ z 3)
        (Z₂ Z₃ : SpaceTime → SoundState) (R₂ R₃ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
        (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((outerLayerFrequency z 1)^(-(N₂:ℝ)+D₂)) q₂)
        (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) R₃ ((outerLayerFrequency z 2)^(-(N₃:ℝ)+D₃)) q₃)
        (step₃ : ExactOuterLayerUpdate q₃ outerPacketVelocityGradientCost (outerLayerRadialCost C z 2) second third)
        (Bflow : ℝ) (Φ₃ : ℝ → Space ≃ₜ Space),
        0 < μ ∧ seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        Nonempty (ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first second) ∧
        second.flow = sol₂.flow ∧ third.flow = sol₃.flow ∧ third.target = second.nextPacketTarget ∧
        μ*first.nextPacketStop ≤ S ∧ second.nextPacketStop ≤ first.nextPacketStop ∧
        Summable (outerPositivePacketHessianCharge μ z) ∧ (∑' j,outerPositivePacketHessianCharge μ z j) < min allowance (1/2) ∧
        SecondPacketSeedClockCurvature S CH first second ∧ ThirdPacketSeedClockCurvature S CH second third.flow ∧
        ClosedPacketRadialEstimate second third.flow step₃.envelope ∧
        OuterParentOnNextWindow third second.nextPacketStop R₃ Bflow packetNextParentDerivativeCost Φ₃ ∧
        ExactPhysicalPacketCurvature second.nextPacketStop (μ^2*absolute) (1/8) third.flow ∧
        OuterPacketPositiveRayHistory third S absolute Φ₃ ∧
        (let support := OuterPacketPhysicalSupportRadius third Φ₃
         let K := outerPositiveHistoryHessianCap CH
         let H := K*outerShearSize z 2*outerShearSize z 3
         if keepMaterial then support ∧ OuterClosedSlowVelocityGradient μ second.nextPacketStop (outerShearSize z 3) third.flow ∧
           SlowPacketHistoryCurvature μ (μ*second.nextPacketStop) S H 1 third.flow ∧
           OuterPacketPositiveRayHistory third S H Φ₃ ∧
           OuterPacketMaterialAmplitude third Φ₃ packetNextParentDerivativeCost K
         else support) := by
  obtain ⟨L,Dinit,CH,hL,hi,hCH,build⟩ := exists_actual_fourth_packet_parent
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  refine ⟨L,Dinit,CH,hL,hi,hCH,?_⟩
  intro q₂ q₃ hq₂ hq₃ allowance share
  obtain ⟨Cflow,_,use⟩ := build q₂ q₃ hq₂ hq₃
  filter_upwards [use share] with μ built
  intro X z S C absolute
  obtain ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ₃,
    hμ,hseed,init,g₁,step₂,same₂,same₃,target,clock,inside,summable,paid,
    pressure₂,pressure₃,radial,slab,physical,history,support,velocity,slow,newRay,material,_⟩ := built
  refine ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ₃,
    hμ,hseed,init,g₁,step₂,same₂,same₃,target,clock,inside,summable,paid,
    pressure₂,pressure₃,radial,slab,physical,history,?_⟩
  cases keepMaterial with
  | false => exact support
  | true => exact ⟨support,velocity,slow,newRay,material⟩

end ChaplyginBlowup.Seed
