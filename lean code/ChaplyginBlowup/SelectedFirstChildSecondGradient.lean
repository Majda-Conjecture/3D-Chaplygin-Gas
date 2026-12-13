import ChaplyginBlowup.FirstPacketClosedStateIncrementOnNewtonChild
import ChaplyginBlowup.FirstPacketInitialHistoryOnNewtonChild
import ChaplyginBlowup.FirstChildSecondHistoryGradient

/-! The global slow-gradient estimate and actual center shear of the
selected first child, retained on the same positive-history particles. -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The Fourier budget, optionally together with the closed physical Mach
state of that same seed. The common constant precedes selection of Mach. -/
def SeedInitialHistoryBudget (keepState : Bool) (s η C μ T : ℝ) (f : Flow) : Prop :=
  match keepState with
  | false => ExactSeedInitialFourierBudget s (C*μ^(1/(1+η):ℝ)) f
  | true => ExactSeedInitialFourierBudget s (C*μ^(1/(1+η):ℝ)) f ∧ SeedMachStateBound T μ C f

theorem seedInitialHistoryBudget_of_physical (keepState : Bool)
    {s η C K μ T : ℝ} {f : Flow} (hμ : 0 ≤ μ)
    (initial : ExactSeedInitialFourierBudget s (C*μ^(1/(1+η):ℝ)) f) (state : SeedMachStateBound T μ K f) :
    SeedInitialHistoryBudget keepState s η (if keepState then max C K else C) μ T f := by
  cases keepState with
  | false => exact initial
  | true =>
    obtain ⟨v,c,velocity,density,sound,budget⟩ := initial
    refine ⟨⟨v,c,velocity,density,sound,budget.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hμ _))⟩,?_⟩
    intro t x
    exact ⟨(state t x).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ),
      (state t x).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ))⟩

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14500 in
def SecondPacketGradientOnFirstChild (s η Rm Cmajor L Dinit Ch Cflow Dparent E : ℝ)
    (Cprofile : ℕ → ℝ) (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ)
    (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (budget ζ μ R : ℝ)
    (child : ExactOuterLayer μ ((μ^(-1/(Rm*L)))^(1/4:ℝ)) 1)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) (keepSeedState : Bool := false) : Prop :=
  let X := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  let seedTime := 6*X^(-(498:ℝ))
  let C := max Ch 96
  let C_H := C+2*C*(64*Real.exp 6+1)+3
  let G := 1+(1+Rm)*Real.log (X^L)
  let Pparent := Real.exp (Dparent*G)
  let Rmean := max (μ⁻¹*X^(9034:ℕ)) (Pparent^(45:ℕ))
  let P₀ := 4*max (Pparent^(2:ℕ)) (Real.exp (E*z))
  let Yquarter := Real.exp (z^(3/2:ℝ)/4)
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  let Bflow := (dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))
  ∃ (hμ : 0 < μ) (old : ExactOuterLayer μ z 0)
    (ray : FirstOuterRayPhysicalFlow μ S (Real.exp (-8*z)) (Real.exp (Cflow*G)) (Function.uncurry old.flow.v))
    (hf : 1 ≤ outerLayerFrequency z 0) (hR : 1 ≤ R)
    (Φ : ℝ → Space ≃ₜ Space),
    old.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (seedTime/μ) old.flow ∧
    ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
    IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean
      (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z)) Pparent P₀ Yquarter
      (min εsolver (εcap:ℝ)) X Ch εsolver Csolver Bphys γ Cq Dq child ∧
    FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext ∧
    ExactPhysicalPacketCurvature (S/μ) (C_H*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow ∧
    FirstChildSecondCenterData child (S/μ) R Bflow Cnext seedTime
      (C_H*outerShearSize z 0*outerShearSize z 1) budget ζ Φ ∧
    FirstChildSlowGradientOnWindow ray child ∧ SecondPacketHistoryGradientAtActivation child ζ Φ ∧
    SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal (3*(εcap:ℝ))) child.flow ∧
    |child.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹ ∧
    μ ≤ 1 ∧ 12000 ≤ X ∧ ray.data.Θ ≤ 4*X^2 ∧ S ≤ seedTime ∧
    SolvesOn old.flow (seedTime/μ) ∧ SeedMachEnthalpyHessianBound (seedTime/μ) μ X Ch old.flow ∧
    FirstPacketInitialHistoryAtOrder q (outerLayerFrequency z 0) old.flow child.flow ∧
    FirstPacketStateIncrementOnSeed old.flow child.flow (S/μ) μ

/-- The first child on its entire slow slab, priced on the original seed clock. -/
def FirstLayerSeedClockHistory (μ X Ch budget : ℝ) (first : ExactOuterLayer μ (X^(1/4:ℝ)) 1) : Prop :=
  let z := X^(1/4:ℝ)
  let C := max Ch 96
  let CH := C+2*C*(64*Real.exp 6+1)+3
  SlowPacketHistoryCurvature μ (outerSlowWidth z 0+6*outerSlowWidth z 1) (6*X^(-(498:ℝ)))
    (CH*outerShearSize z 0*outerShearSize z 1) budget first.flow

def SecondPacketGradientAtMach (s η Rm Cmajor L Dinit Ch Cflow Dparent E : ℝ)
    (Cprofile : ℕ → ℝ) (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ)
    (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (budget ζ μ : ℝ)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) (retainClock : Bool := false) (keepSeedState : Bool := false) : Prop :=
  ∃ (child : ExactOuterLayer μ ((μ^(-1/(Rm*L)))^(1/4:ℝ)) 1) (R : ℝ),
    let gradient := SecondPacketGradientOnFirstChild s η Rm Cmajor L Dinit Ch Cflow Dparent E Cprofile
      Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget ζ μ R child εcap keepSeedState
    if retainClock then gradient ∧ FirstLayerSeedClockHistory μ (μ^(-1/(Rm*L))) Ch budget child else gradient

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14500 in
set_option maxHeartbeats 26000000 in
theorem eventually_selected_first_child_second_packet_gradient
    {s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ}
    {Cprofile : ℕ → ℝ} {Cnext Bphys γ εsolver Csolver Cq Dq : ℝ}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {budget ζ : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cflow) (hN : 1 ≤ N) (hq : 1 ≤ q)
    (small : budget ≤ 1) (hζ : 0 < ζ)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) (retainClock : Bool := false) (keepSeedState : Bool := false) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      SelectedFirstChildOnSeedClock s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime
        Dparent E Cprofile Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget μ εcap →
      SecondPacketGradientAtMach s η Rm Cmajor L (if keepSeedState then max Dinit Kstate else Dinit) Ch Cflow Dparent E Cprofile
        Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget ζ μ εcap retainClock keepSeedState := by
  let price := finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*Cprofile N
  have hMach := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have spatial := eventually_first_corrected_child_spatial_velocity_gradient N hN
    (price := price) (Cw := Cweighted) hRm hL hCf
  filter_upwards [fast.eventually (eventually_first_child_activation_scales hζ),spatial,
    eventually_first_packet_initial_history_on_newton_child hMach q N hq price,
    eventually_first_packet_closed_state_increment_on_newton_child hMach q N price] with μ scales derivative readInitial readState
  intro selected
  obtain ⟨hμ,hμ₁,hX,old,seed,initial,seedState,hessian,inside,state,ray,target,height,theta,sigma,
    _coupling,_tilt,_time,hf,R,hR,hf₂,_lo,_hi,child,cert,window,physical,curvature,radial,firstRatio⟩ := selected
  have gradient : SecondPacketGradientOnFirstChild s η Rm Cmajor L
      (if keepSeedState then max Dinit Kstate else Dinit) Ch Cflow Dparent E Cprofile
      Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget ζ μ R child εcap keepSeedState := by
    unfold SecondPacketGradientOnFirstChild
    intro X z S seedTime C C_H G Pparent Rmean P₀ Yquarter d₀ k₀ dLow Bflow
    have seedClock : S ≤ seedTime := ((div_lt_div_iff_of_pos_right hμ).mp inside).le
    have horizon : S = ray.data.targetTime+6*outerSlowWidth z 1 := by rw [target]
    have coefficient : finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z) ≤ price*z :=
      (mul_assoc _ _ _).symm.le
    obtain ⟨a,V,leading,gradient⟩ := derivative ray hμ hq inside.le coefficient theta sigma height state.weighted cert
    have hz : 3 ≤ z := scales.1
    have slow := cert.slow_gradient_on_window leading (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by linarith only [hz])) height gradient
    obtain ⟨Φ,center⟩ := cert.second_packet_at_spatial_center window physical curvature target horizon seedClock small hf₂ scales
    exact ⟨hμ,old,ray,hf,hR,Φ,seed,seedInitialHistoryBudget_of_physical keepSeedState hμ.le initial seedState,
      target,height,cert,window,physical,center,slow,
      slow.on_next_particles hμ hf window center,radial,firstRatio,hμ₁,hX,theta,seedClock,state.parent.solves,hessian,
      readInitial (seed := old) (first := child) ray theta sigma height coefficient cert,
      readState (seed := old) (first := child) ray height coefficient cert⟩
  refine ⟨child,R,?_⟩
  cases retainClock with
  | false => exact gradient
  | true => exact ⟨gradient,curvature⟩

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14500 in
set_option maxHeartbeats 26000000 in
theorem exists_first_child_with_second_packet_gradient
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) (retainClock : Bool := false) (keepSeedState : Bool := false) :
    let Rm := s+11+s/η
    ∃ (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ) (Nmin : ℕ),
      0 < Cnext ∧ 0 ≤ Bphys ∧ 0 < γ ∧ 0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∃ (Cmajor L Dinit Ch Cflow Dparent E : ℝ) (Cprofile : ℕ → ℝ),
      1 ≤ Cmajor ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Ch ∧ 0 ≤ Cflow ∧
      1 ≤ Dparent ∧ 1 ≤ E ∧ (∀ n, 1 ≤ Cprofile n) ∧
      ∀ N : ℕ, Nmin ≤ N → ∀ budget ζ : ℝ, 0 < budget → budget ≤ 1 → 0 < ζ →
        ∀ᶠ μ : ℝ in 𝓝[>] 0,
          SecondPacketGradientAtMach s η Rm Cmajor L Dinit Ch Cflow Dparent E Cprofile
            Cnext Bphys γ εsolver Csolver Cq Dq q bLin b
            ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N budget ζ μ εcap retainClock keepSeedState := by
  intro Rm
  obtain ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hSolver,hCq,hDq,hNmin,selection⟩ :=
    exists_first_corrected_child_on_seed_history_clock basis hs hη hδ q bLin b hsq hLin hb hq εcap
  refine ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hSolver,hCq,hDq,hNmin,?_⟩
  obtain ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,
    _hState,hCh,hFlow,_hWeighted,_hTime,hD,hE,hProfile,select⟩ := selection
  have hi : 0 < (if keepSeedState then max Dinit Kstate else Dinit) := by
    cases keepSeedState with
    | false => exact hInit
    | true => exact hInit.trans_le (le_max_left _ _)
  refine ⟨Cmajor,L,_,Ch,Cflow,Dparent,E,Cprofile,hMajor,hL,hi,hCh,hFlow,hD,hE,hProfile,?_⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have oneQ : 1 ≤ q := by exact_mod_cast (show (1:ℝ) ≤ (q:ℝ) by linarith only [hs,hsq])
  intro N hN budget ζ positive small hζ
  have oneN : 1 ≤ N := (by decide : 1 ≤ 6).trans ((le_max_left 6 _).trans (hNmin.trans hN))
  exact (select N hN budget positive).mp
    (eventually_selected_first_child_second_packet_gradient hRm hL hFlow oneN oneQ small hζ εcap retainClock keepSeedState)

end ChaplyginBlowup.Seed
