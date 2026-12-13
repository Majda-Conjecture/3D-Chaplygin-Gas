import ChaplyginBlowup.ActualFirstToSecondOuterLayerUpdate
import ChaplyginBlowup.OuterRadialStateMargins
import ChaplyginBlowup.OuterPacketActivationFloor

/-! The two low-order inverse tolerances and the strict physical state of
the actual second Newton solution on its next closed window (§6.5). -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz

/-- The total radial budget of this second solution passes both inverse
tests and bounds its physical velocity and reciprocal density on the slab. -/
structure SecondPacketRadialState {μ z : ℝ} (next : ExactOuterLayer μ z 2)
    (cap : Ioc (0:ℝ) 1) (δ εmean ε : ℝ) : Prop where
  reserve : 3*(cap:ℝ)+δ*μ^2 ≤ 6*(cap:ℝ)
  density : 3*(cap:ℝ)+δ*μ^2 ≤ annularDensityThreshold*(1/2)/4
  inverses : 21*(3*(cap:ℝ)+δ*μ^2) ≤ min (min εmean 1) ε
  radial : SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal (3*(cap:ℝ)+δ*μ^2)) next.flow
  state : ∀ w ∈ Icc (0:ℝ) next.nextPacketStop ×ˢ (univ : Set Space),
    let c := (next.flow.ρ w.1 w.2)⁻¹
    (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
      ‖next.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c

/-- The second layer spends at most the reserved half-cap at sufficiently
small Mach, with the first cap and the increment coefficient already fixed. -/
theorem eventually_second_packet_radial_increment_le (cap : Ioc (0:ℝ) 1) (δ : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, δ*μ^2 ≤ 3*(cap:ℝ) := by
  have lim : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have zero := (lim.pow 2).const_mul δ
  rw [show δ*(0:ℝ)^2 = 0 by ring] at zero
  exact (zero.eventually_lt_const (mul_pos (by norm_num) cap.property.1)).mono fun _ h => h.le

/-- Recover the strict state from this correction's reflection and spatial
Sobolev field, using the actual sum of its two radial moments. -/
theorem ClosedSeedNewtonSolution.second_packet_radial_state
    {μ z T aw R err δ εmean ε : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
    (sol : ClosedSeedNewtonSolution Z T aw R err q) {next : ExactOuterLayer μ z 2}
    (same : next.flow = sol.flow) (inside : next.nextPacketStop ≤ T) {cap : Ioc (0:ℝ) 1}
    (hδ : 0 ≤ δ) (increment : δ*μ^2 ≤ 3*(cap:ℝ))
    (tests : ∀ d : ℝ, d ≤ 6*(cap:ℝ) → d ≤ annularDensityThreshold*(1/2)/4 ∧
      21*d ≤ min (min εmean 1) ε)
    (budget : SeedSpatialRadialEnvelope next.nextPacketStop
      (ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2)) next.flow) :
    SecondPacketRadialState next cap δ εmean ε := by
  let d := 3*(cap:ℝ)+δ*μ^2
  have hcap : 0 ≤ 3*(cap:ℝ) := mul_nonneg (by norm_num) cap.property.1.le
  have hinc : 0 ≤ δ*μ^2 := mul_nonneg hδ (sq_nonneg _)
  have reserve : d ≤ 6*(cap:ℝ) := by dsimp only [d]; linarith only [increment]
  obtain ⟨density,both⟩ := tests d reserve
  have radial : SeedSpatialRadialEnvelope next.nextPacketStop (ENNReal.ofReal d) next.flow := by
    simpa only [d,ENNReal.ofReal_add hcap hinc] using budget
  refine ⟨reserve,density,both,radial,?_⟩
  rw [same] at radial ⊢
  exact sol.strict_state_of_radial_budget inside (add_nonneg hcap hinc)
    (by linarith only [density,annularDensityThreshold_le_half]) radial

/-- At the two prescribed finite cutoffs one obtains the seed, its selected
first layer, and the real second correction. Its actual activation inherits
the seed time floor and its next window retains the two low-order tolerances. -/
theorem exists_actual_second_packet_radial_state
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) :
    let cap := secondPacketReservedCap basis bLin bStar hLin
    let εmean := secondPacketPrefixRadialTolerance basis bLin hLin
    let εsolver := secondPacketNewtonRadialTolerance basis (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (0:ℝ) < 1/32) (zero_le_one : (0:ℝ) ≤ 1) bLin bStar hLin
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ 1 ∧
    ∃ (L Dinit : ℝ) (Nmin₁ : ℕ), 1 ≤ L ∧ 0 < Dinit ∧
    ∀ q₂ : ℕ, 1 ≤ q₂ → ∃ (Dq₂ CflowNew : ℝ) (Nmin₂ : ℕ),
    ∀ N₂ : ℕ, Nmin₂ ≤ N₂ → ∀ N₁ : ℕ, Nmin₁ ≤ N₁ → ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/((s+11+s/η)*L))
      let z := X^(1/4:ℝ)
      let freq := outerLayerFrequency z 1
      let cost := outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z 1
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
        (R : ℝ) (Z : SpaceTime → SoundState)
        (correction : ClosedSeedNewtonSolution Z first.nextPacketStop (5/4) R (freq^(-(N₂:ℝ)+Dq₂)) q₂)
        (step : ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) cost first next) (Φ : ℝ → Space ≃ₜ Space),
        seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        μ*first.target = outerSlowWidth z 0 ∧ next.flow = correction.flow ∧
        next.target = first.nextPacketTarget ∧
        (∀ n : ℕ, outerSlowWidth (outerFastScale z n) 0 ≤ μ*next.target) ∧
        next.parentGradient = μ⁻¹ • fderiv ℝ (first.flow.v next.target) 0 ∧
        AntitoneOn step.envelope (Ioi 0) ∧
        OuterParentOnNextWindow next first.nextPacketStop R (CflowNew*(1+Real.log freq))
          packetNextParentDerivativeCost Φ ∧ SecondPacketRadialState next cap δ εmean ε := by
  intro cap εmean εsolver
  obtain ⟨ε,hε,small,power,tests⟩ := secondPacketReservedCap_spec basis bLin bStar hLin
  obtain ⟨Cnext,Bphys,γ,ε₁,Csolver,Cq,Dq,Nmin₁,_,_,_,_,_,_,_,_,
    Cmajor,L,Dinit,Ch,Cflow,Dparent,E,Cprofile,_,hL,hInit,_,_,_,_,_,build⟩ :=
    actual_first_to_second_outer_layer_update_at_reserved_cap basis hs hη hδ q₁ bLin b₁ bStar
      hsq hLin hb hq₁ (retainWindow := true)
  refine ⟨ε,hε,small,power,L,Dinit,Nmin₁,hL,hInit,?_⟩
  intro q₂ hq₂
  obtain ⟨Dq₂,Cnew,Nmin₂,_,_,order⟩ := build q₂ hq₂
  refine ⟨Dq₂,Cnew,Nmin₂,?_⟩
  intro N₂ hN₂ N₁ hN₁
  obtain ⟨Rexp,_,selected⟩ := order N₂ hN₂
  filter_upwards [selected N₁ hN₁,eventually_second_packet_radial_increment_le cap δ] with μ input increment
  intro X z freq cost
  obtain ⟨⟨first,Rfirst,firstData,update⟩,_⟩ := input
  obtain ⟨R,Z,next,correction,step,Φ,same,target,anti,slab,radial⟩ :=
    SecondPacketGradientOnFirstChild.next_window_of_exact_update (retainRay := false) firstData update
  obtain ⟨hμ,seed,_,_,_,_,hSeed,initial,_,_,cert,window,_,center,_,_,_,_,_,hX,_,_,_,_⟩ := firstData
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 12000).trans hX) (by norm_num)
  have firstClock : μ*first.target = outerSlowWidth z 0 := center.2.1.1
  have advance := window.2.1.le.trans_eq target.symm
  exact ⟨seed,first,next,R,Z,correction,step,Φ,hSeed,initial,cert.2.2.1,firstClock,same,target,
    outer_positive_activation_floor hz hμ.le firstClock advance,step.parentAtTarget,anti,slab,
    correction.second_packet_radial_state same slab.stop_inside.le hδ.le increment tests radial⟩

end ChaplyginBlowup.Seed
