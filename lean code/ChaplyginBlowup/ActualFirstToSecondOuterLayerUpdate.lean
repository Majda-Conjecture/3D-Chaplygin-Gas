import ChaplyginBlowup.SelectedFirstChildSecondGradient
import ChaplyginBlowup.SecondPacketCommonRadialCap
import ChaplyginBlowup.SecondPacketExactUpdateOnSelectedChild
import ChaplyginBlowup.FirstChildFlowBoundsForSecondPacket
import ChaplyginBlowup.ExactOuterNextWindowRadialReserve

/-! Section 6.5 at the first positive activation. Select the first exact
child with a cap fixed by both second-packet inverses. On that very child,
use the seed clock, its positive-history ray and its scheduled flow to
produce the second Newton correction and the exact outer-layer update. -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz Ray

private theorem eventually_second_packet_parent_flow_cost (B : ℝ) :
    ∀ᶠ z : ℝ in atTop, 16*(1+1*(1+(0+B+3))) ≤ (outerFastScale z 1)^(1/8:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
      (eventually_ge_atTop (16*(1+1*(1+(0+B+3)))))] with z hz cost
  have scale : (outerFastScale z 1)^(1/8:ℝ) = z^(1/4:ℝ) := by
    change (z^2)^(1/8:ℝ) = _
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hz)]
    norm_num
  exact cost.trans_eq scale.symm

/-- The same-radius first-layer certificate and second correction at all
admissible finite cutoffs. The cap is fixed before the second retained order. -/
def FirstToSecondOuterUpdatesAtCap (s η δbudget Rm : ℝ) (q₁ bLin b₁ : ℕ) (hb₁ : 6 ≤ b₁)
    (cap : Ioc (0:ℝ) 1) (retainWindow retainRay : Bool) (readout : SecondPacketReadout)
    (keepSeedState : Bool := false) : Prop :=
    ∃ (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ) (Nmin₁ : ℕ),
      0 < Cnext ∧ 0 ≤ Bphys ∧ 0 < γ ∧ 0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q₁+20)) ≤ Nmin₁ ∧
    ∃ (Cmajor L Dinit Ch Cflow Dparent E : ℝ) (Cprofile : ℕ → ℝ),
      1 ≤ Cmajor ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Ch ∧ 0 ≤ Cflow ∧
      1 ≤ Dparent ∧ 1 ≤ E ∧ (∀ n, 1 ≤ Cprofile n) ∧
    let C := max Ch 96
    let CH := C+2*C*(64*Real.exp 6+1)+3
    let ζ := (16*(secondPacketHistoryActionConstant CH+1))⁻¹
    ∀ q₂ : ℕ, 1 ≤ q₂ →
    ∃ (Dq₂ CflowNew : ℝ) (Nmin₂ : ℕ), 1 ≤ CflowNew ∧
      max 6 (max ⌈Dq₂⌉₊ (⌈Dq₂⌉₊+q₂+20)) ≤ Nmin₂ ∧
    ∀ N₂ : ℕ, Nmin₂ ≤ N₂ → ∃ Rexp : ℝ, 1 ≤ Rexp ∧
    ∀ N₁ : ℕ, Nmin₁ ≤ N₁ → ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let seedTime : ℝ := 6*X^(-(498:ℝ))
      let Tseed := seedTime/μ
      let first (child : ExactOuterLayer μ z 1) (R : ℝ) :=
        let gradient := SecondPacketGradientOnFirstChild s η Rm Cmajor L Dinit Ch Cflow Dparent E Cprofile
          Cnext Bphys γ εsolver Csolver Cq Dq q₁ bLin b₁ hb₁ N₁ readout.firstBudget ζ μ R child cap keepSeedState
        if readout.keepsCurvature then gradient ∧ FirstLayerSeedClockHistory μ X Ch readout.firstBudget child else gradient
      let second (child : ExactOuterLayer μ z 1) (R : ℝ) :=
        HasSecondPacketExactUpdate child q₂ N₂ Dq₂ R Rexp Tseed δbudget CflowNew retainWindow retainRay readout
          (SecondPacketSeedClockCurvature seedTime CH child)
      (∃ child R, first child R ∧ second child R) ∧
      (∀ child R, first child R → second child R)

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
/-- Extend any first layer and its original radius at a cap satisfying both
low-order thresholds. The existential also supplies such a layer from the seed. -/
theorem first_to_second_outer_layer_update_at_cap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δbudget : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδbudget : 0 < δbudget)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁)
    (cap : Ioc (0:ℝ) 1)
    (thresholds : ∃ ε : ℝ, 0 < ε ∧
      ε ≤ secondPacketNewtonRadialTolerance basis (by norm_num : 1 ≤ (2:ℝ))
        (by norm_num : (0:ℝ) < 1/32) (zero_le_one : (0:ℝ) ≤ 1) bLin bStar hLin ∧
      ε^(4/3:ℝ) ≤ 1 ∧ 3*(cap:ℝ) ≤ annularDensityThreshold*(1/2)/4 ∧
      21*(3*(cap:ℝ)) ≤ min (min (secondPacketPrefixRadialTolerance basis bLin hLin) 1) ε)
    (retainWindow : Bool := false) (retainRay : Bool := false)
    (readout : SecondPacketReadout := .ofFlags retainWindow retainRay) (keepSeedState : Bool := false) :
    let Rm := s+11+s/η
    let hb₁ : 6 ≤ b₁ := (by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)
    FirstToSecondOuterUpdatesAtCap s η δbudget Rm q₁ bLin b₁ hb₁ cap retainWindow retainRay readout keepSeedState := by
  intro Rm hb₁
  unfold FirstToSecondOuterUpdatesAtCap
  have hi : 1 ≤ (2:ℝ) := by norm_num
  have hk : (0:ℝ) < 1/32 := by norm_num
  obtain ⟨ε,hε,solverCap,powerCap,densityCap,commonCap⟩ := thresholds
  obtain ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin₁,hNext,hPhys,hγ,hSolver,hCsolver,
    hCq,hDq,hN₁,Cmajor,L,Dinit,Ch,Cflow,Dparent,E,Cprofile,hMajor,hL,hInit,hCh,hFlow,
    hD,hE,hProfile,select⟩ :=
    exists_first_child_with_second_packet_gradient basis hs hη hδbudget q₁ bLin b₁ hsq hLin hb hq₁ cap readout.keepsCurvature keepSeedState
  refine ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin₁,hNext,hPhys,hγ,hSolver,hCsolver,
    hCq,hDq,hN₁,Cmajor,L,Dinit,Ch,Cflow,Dparent,E,Cprofile,hMajor,hL,hInit,hCh,hFlow,hD,hE,hProfile,?_⟩
  intro C CH ζ
  have hC : 0 ≤ C := hCh.le.trans (le_max_left _ _)
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  have hζ : 0 < ζ := by
    dsimp only [ζ,secondPacketHistoryActionConstant]
    positivity
  obtain ⟨_,_,second⟩ := exists_second_outer_layer_update_on_selected_first_child basis hi hk
    zero_le_one (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by norm_num)
    bLin bStar hLin 2 Cnext CH δbudget zero_le_two hNext.le hδbudget retainWindow retainRay readout
  intro q₂ hq₂
  obtain ⟨_,_,_,_,_,Dq₂,CflowNew,Nmin₂,_,hNew,_,hN₂,chooseSecond⟩ := second q₂ hq₂
  refine ⟨Dq₂,CflowNew,Nmin₂,hNew,hN₂,?_⟩
  intro N₂ order₂
  obtain ⟨_,Rexp,_,hRexp,update⟩ :=
    chooseSecond order₂ 101 le_rfl hMajor (by norm_num : (0:ℝ) ≤ 2) hε solverCap powerCap
  refine ⟨Rexp,hRexp,?_⟩
  intro N₁ order₁
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let B := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)*Bphys
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have firstPositive : 0 < readout.firstBudget := by unfold SecondPacketReadout.firstBudget; split <;> norm_num
  have firstCap : readout.firstBudget ≤ 1 := by unfold SecondPacketReadout.firstBudget; split <;> norm_num
  filter_upwards [select N₁ order₁ readout.firstBudget ζ firstPositive firstCap hζ,fast.eventually update,
    fast.eventually (eventually_second_packet_actual_geometry_with_history Cnext CH Ch hNext.le hCh.le),
    fast.eventually (eventually_first_child_activation_scales hζ),
    fast.eventually (eventually_second_packet_parent_flow_cost B),
    eventually_outer_quarter_frequency_pays_mach_inverse hMach zero_lt_one,
    eventually_outer_packet_signed_hessian_sum_at_mach hMach (by norm_num : (0:ℝ) < 1/2)]
    with μ selected build geometry scales paid quarter historyCost
  intro X z seedTime Tseed first updated
  have extend (child : ExactOuterLayer μ z 1) (R : ℝ) (onChild : first child R) : updated child R := by
    have basic : SecondPacketGradientOnFirstChild s η Rm Cmajor L Dinit Ch Cflow Dparent E Cprofile
        Cnext Bphys γ εsolver Csolver Cq Dq q₁ bLin b₁ hb₁ N₁ readout.firstBudget ζ μ R child cap keepSeedState := by
      by_cases keep : readout.keepsCurvature = true
      · exact ((if_pos keep).mp onChild).1
      · exact (if_neg keep).mp onChild
    obtain ⟨hμ,old,ray,hf,hR,Φ,seed,initial,target,height,cert,window,physical,center,gradient,activation,
      radial,firstRatio,hμ₁,hX,theta,seedClock,oldSolves,oldHessian,_⟩ := basic
    have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
    have frame : z^4 = X := by
      change (X^(1/4:ℝ))^4 = X
      rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx)]
      norm_num
    have seedSmall : 6*X^(-(498:ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (zero_le_one.trans hx),Real.rpow_ofNat,← div_eq_mul_inv]
      exact (div_le_one (pow_pos (zero_lt_one.trans_le hx) _)).mpr
        (((by norm_num : (6:ℝ) ≤ 12000).trans hX).trans (le_self_pow₀ hx (by decide : (498:ℕ) ≠ 0)))
    have mach : μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) := (quarter 0).1
    have history := center.normalized_second_packet_history hμ hCH (le_refl ζ) window activation
    have amplitude := history.extend_to_window hμ window center
    have thetaAtScale : ray.data.Θ ≤ 4*(z^4)^2 := by simpa only [frame] using theta
    have seedHessian : SeedMachEnthalpyHessianBound Tseed μ (z^4) Ch old.flow := by
      simpa only [frame] using oldHessian
    have actual := geometry cert mach (Real.exp_pos _) target thetaAtScale scales.2.2.2.1 gradient
      oldSolves (div_le_div_of_nonneg_right seedClock hμ.le) seedHessian window center amplitude
    obtain ⟨_,_,_,_,_,_,_,_,jets,_⟩ := center.1
    have ⟨flowCost,radius⟩ := first_child_flow_bounds_for_second_packet
      ((by norm_num : (1:ℝ) ≤ 3).trans scales.1) hB (le_refl (0:ℝ)) (le_refl (1:ℝ))
      (zero_lt_one.trans_le hR) paid jets.1
    have clock : μ*Tseed ≤ 1 := by
      change μ*(6*X^(-(498:ℝ))/μ) ≤ 1
      rwa [mul_div_cancel₀ _ hμ.ne']
    have absPos : 0 ≤ CH*(μ^2*outerShearSize z 0*outerShearSize z 1) :=
      mul_nonneg hCH (mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans scales.2.1))
        (zero_le_one.trans (scales.2.1.trans scales.2.2.1)))
    have raw := build cert (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hx) _)) hμ.le)
      clock hμ₁ mach target (seedClock.trans seedSmall) seedClock flowCost radius radius
      window center gradient physical (by norm_num) absPos firstCap (mul_nonneg (by norm_num) cap.property.1.le)
      densityCap commonCap hR radial actual firstRatio
    apply raw.map_readout
    intro keep next increment
    have original : FirstLayerSeedClockHistory μ X Ch readout.firstBudget child :=
      ((if_pos keep).mp onChild).2
    rw [SecondPacketReadout.firstBudget,if_pos keep] at original
    have time : μ*child.nextPacketStop ≤ outerSlowWidth z 0+6*outerSlowWidth z 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hμ).mp window.2.2.2.2.2.1.le
    have reserve := (historyCost.1.le_tsum 1 (fun n _ => outerPacketSignedHessianCost_nonneg μ z n)).trans historyCost.2.le
    exact SecondPacketSeedClockCurvature.of_increment original increment hμ time
      ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hx) _),seedSmall⟩ hCH scales reserve
  obtain ⟨child,R,onChild⟩ := selected
  exact ⟨⟨child,R,onChild,extend child R onChild⟩,extend⟩

/-- The update at the stricter cap which leaves room for the next window's
radial increment. The cap and both inverse tolerances precede Mach. -/
theorem actual_first_to_second_outer_layer_update_at_reserved_cap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δbudget : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδbudget : 0 < δbudget)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁)
    (retainWindow : Bool := false) (retainRay : Bool := false)
    (readout : SecondPacketReadout := .ofFlags retainWindow retainRay) (keepSeedState : Bool := false) :
    let cap := secondPacketReservedCap basis bLin bStar hLin
    let Rm := s+11+s/η
    let hb₁ : 6 ≤ b₁ := (by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)
    FirstToSecondOuterUpdatesAtCap s η δbudget Rm q₁ bLin b₁ hb₁ cap retainWindow retainRay readout keepSeedState := by
  intro cap Rm hb₁
  obtain ⟨ε,hε,small,power,reserve⟩ := secondPacketReservedCap_spec basis bLin bStar hLin
  obtain ⟨density,both⟩ := reserve (3*(cap:ℝ)) (by linarith only [cap.property.1])
  exact first_to_second_outer_layer_update_at_cap basis hs hη hδbudget q₁ bLin b₁ bStar hsq hLin hb hq₁
    cap ⟨ε,hε,small,power,density,both⟩ retainWindow retainRay readout keepSeedState

/-- For any two fixed retained orders and admissible truncations, the
same first child of the manuscript seed admits the actual positive-time
update. Every first child with the selected certificate can be extended
at that same Mach number. Its smallness threshold may depend on both
truncations. With `retainWindow := true` the same second Newton solution
also supplies its initialized physical particles and next-window jets.
With `retainRay := true` it supplies the window and the central shear on
its actual second ray throughout the original closed slab. With
`readout := .curvature` and two retained derivatives, that same correction
has a signed slow Hessian budget of one on the full seed clock. The
`parent` readout also retains its full closed slow velocity gradient. -/
theorem exists_actual_first_to_second_outer_layer_update
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δbudget : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδbudget : 0 < δbudget)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁)
    (retainWindow : Bool := false) (retainRay : Bool := false)
    (readout : SecondPacketReadout := .ofFlags retainWindow retainRay) (keepSeedState : Bool := false) :
    let Rm := s+11+s/η
    let hb₁ : 6 ≤ b₁ := (by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)
    ∃ cap : Ioc (0:ℝ) 1, FirstToSecondOuterUpdatesAtCap s η δbudget Rm q₁ bLin b₁ hb₁ cap retainWindow retainRay readout keepSeedState := by
  intro Rm hb₁
  obtain ⟨ε,cap,hε,solver,power,density,both⟩ :=
    exists_second_packet_common_radial_cap basis (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (0:ℝ) < 1/32) (zero_lt_one : (0:ℝ) < 1) bLin bStar hLin
  exact ⟨cap,first_to_second_outer_layer_update_at_cap basis hs hη hδbudget q₁ bLin b₁ bStar hsq hLin hb hq₁
    cap ⟨ε,hε,solver,power,density,both⟩ retainWindow retainRay readout keepSeedState⟩

/-- Read the closed window, its physical particles and the propagated
radial reserve from the actual second correction of this certified first
child. The two moments of the new increment were paid on the seed clock. -/
theorem SecondPacketGradientOnFirstChild.next_window_of_exact_update
    {s η Rm Cmajor L Dinit Ch Cflow Dparent E : ℝ} {Cprofile : ℕ → ℝ}
    {Cnext Bphys γ εsolver Csolver Cq Dq : ℝ} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {budget ζ μ R : ℝ} {cap : Ioc (0:ℝ) 1}
    {first : ExactOuterLayer μ ((μ^(-1/(Rm*L)))^(1/4:ℝ)) 1}
    (parent : SecondPacketGradientOnFirstChild s η Rm Cmajor L Dinit Ch Cflow Dparent E Cprofile
      Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget ζ μ R first cap)
    {q₂ N₂ : ℕ} {Dq₂ Rexp δ CflowNew : ℝ} {retainRay : Bool} :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let Tseed := 6*X^(-(498:ℝ))/μ
    let freq := outerLayerFrequency z 1
    let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
    HasSecondPacketExactUpdate first q₂ N₂ Dq₂ R Rexp Tseed δ CflowNew true retainRay →
    ∃ (Rcorr : ℝ) (Z : SpaceTime → SoundState) (next : ExactOuterLayer μ z 2)
      (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) Rcorr (freq^(-(N₂:ℝ)+Dq₂)) q₂)
      (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
      next.flow = correction.flow ∧ next.target = first.nextPacketTarget ∧
      AntitoneOn step.envelope (Ioi 0) ∧
      OuterParentOnNextWindow next first.nextPacketStop Rcorr
        (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ ∧
      let radial := SeedSpatialRadialEnvelope next.nextPacketStop
        (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow
      match retainRay with
      | false => radial
      | true => radial ∧ SecondPacketExactCenterOnRay first next := by
  intro X z Tseed freq cost update
  obtain ⟨hμ,_,_,_,_,_,_,_,_,_,_,window,_,_,_,_,old,_,_,_,_,seedClock,_,_⟩ := parent
  obtain ⟨Rcorr,Z,next,correction,step,_,_,_,_,same,target,_,_,anti,meas,price,Φ,_,_,_,data⟩ := update
  obtain ⟨_,_,_,_,_,before,solves,_⟩ := window
  have clock := before.le.trans (div_le_div_of_nonneg_right seedClock hμ.le)
  have radial (onNext : OuterParentOnNextWindow next first.nextPacketStop Rcorr
      (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φ) :=
    spatial_radial_envelope_on_next_packet_window step solves onNext.stop_inside
      (onNext.stop_inside.le.trans clock) old meas anti price
  cases retainRay with
  | false =>
    exact ⟨Rcorr,Z,next,correction,step,Φ,same,target,anti,data.2,radial data.2⟩
  | true =>
    exact ⟨Rcorr,Z,next,correction,step,Φ,same,target,anti,data.2.1,radial data.2.1,data.2.2⟩

end ChaplyginBlowup.Seed
