import ChaplyginBlowup.ReferenceLimitOnPositiveOuterLayers

/-! Select an actual seed, the positive Newton history and its physical
first-singularity limit at every sufficiently small fixed Mach number. -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 28000 in
set_option maxHeartbeats 16000000 in
/-- No first comparison is assumed here. The seed's Fourier estimate is
recorded on that seed. The limit has all-order initial Sobolev regularity,
a finite first singularity and a unique endpoint on the same physical
history. The quantitative Fourier estimate for the limit is a further step. -/
def ActualPositiveReferenceFamily (s η : ℝ) (retainFirstState : Bool := false) : Prop :=
    let basis := stdOrthonormalBasis ℝ AcousticFibre
    let q₀ := max 23 (⌈s+8⌉₊+1)
    ∃ D A K : ℝ, 0 < D ∧ 0 < A ∧
    ∃ (L loss secondLoss E secondProfile : ℕ → ℝ) (N r : ℕ → ℕ),
      (∀ p : ℕ, (p:ℝ) ≤ L p) ∧ (∀ p, 6 ≤ N p ∧ loss p+(p:ℝ)+20 ≤ N p ∧ secondLoss p+(p:ℝ)+20 ≤ N p) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/D)
        let z := X^(1/4:ℝ)
        let S := 6*X^(-(498:ℝ))
        let q := outerManuscriptDerivativeOrder z q₀ L
        let radial := positivePacketRadialBudget basis 5 5 le_rfl μ z S (1/100)
        let signed := positivePacketCurvatureBudget μ z S
        0 < μ ∧
        ∃ (stages : PositiveOuterLayers μ z q)
          (h : PositivePacketNewtonHistory μ z S K radial signed q N loss E 1)
          (w : Flow) (ep : EndpointPair stages.limitTime),
          (∀ j, stages.layer (j+2) = (h.parent (j+1) (Nat.succ_le_succ (Nat.zero_le j))).layer) ∧
          ExactSeedInitialFourierBudget s (A*μ^(1/(1+η):ℝ)) (stages.layer 0).flow ∧
          SeedMachStateBound (S/μ) μ A (stages.layer 0).flow ∧
          (∃ Rfirst, Rfirst ≤ (h.parent 1 le_rfl).radius ∧ FixedOrderFirstNewtonOnSeed q₀ 5 (stages.layer 0) (stages.layer 1) Rfirst ∧
            let history := FirstPacketInitialHistoryAtOrder q₀ (outerLayerFrequency z 0)
              (stages.layer 0).flow (stages.layer 1).flow
            if retainFirstState then history ∧ FirstPacketStateIncrementOnSeed (stages.layer 0).flow
              (stages.layer 1).flow ((outerSlowWidth z 0+6*outerSlowWidth z 1)/μ) μ else history) ∧
          (let first := stages.layer 1
           let p := q 1
           let R := (h.parent 1 le_rfl).radius
           ∃ (trial : SpaceTime → SoundState)
             (sol : ClosedSeedNewtonSolution trial first.nextPacketStop (5/4) R ((outerLayerFrequency z 1)^(-(N p:ℝ)+secondLoss p)) p),
             (stages.layer 2).flow = sol.flow ∧
             SecondNewtonFiniteTrialOnFirstParent first (N p) R (secondProfile p) trial (some (r p,1/8))) ∧
          ReferenceOnPositiveOuterLayers stages w ∧ ep.restrictsTo w ∧
          (∀ t : Icc (0:ℝ) stages.limitTime, ‖ep.1 t‖ ≤ 1) ∧
          (∀ (t : Icc (0:ℝ) stages.limitTime) x, 1/2 ≤ 1+ep.2 t x ∧ 1+ep.2 t x ≤ 3/2) ∧
          ∀ other : EndpointPair stages.limitTime, other.restrictsTo w → other = ep

set_option maxRecDepth 28000 in
set_option maxHeartbeats 16000000 in
theorem exists_actual_positive_reference_at_fixed_mach {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (retainFirstState : Bool := false) : ActualPositiveReferenceFamily s η retainFirstState := by
  unfold ActualPositiveReferenceFamily
  intro basis q₀
  have hFloor : 3 ≤ q₀ := (by decide : 3 ≤ 23).trans (le_max_left _ _)
  have order : s < (q₀:ℝ) := calc
    s < (⌈s+8⌉₊:ℝ)+1 := by linarith only [Nat.le_ceil (s+8)]
    _ ≤ _ := by exact_mod_cast (le_max_right 23 (⌈s+8⌉₊+1))
  obtain ⟨Lseed,A,K,hL,hA,_,_,L,loss,secondLoss,E,secondProfile,N,r,large,cut,built⟩ :=
    exists_actual_newton_history_at_all_positive_cutoffs basis hs hη (by norm_num : (0:ℝ)<1/100)
      (by norm_num : (0:ℝ)<1/100) (zero_le_one : (0:ℝ)≤1) (le_refl (1:ℝ)) (by norm_num : (0:ℝ)<1/8)
      q₀ 5 (max 15 (q₀+4)) 5 order le_rfl (le_max_left _ _) (le_max_right _ _) q₀
      ((by decide : 2 ≤ 3).trans hFloor) (fun _ => 6) (fun _ => 15) (fun _ => 1)
      (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
  let D := (s+11+s/η)*Lseed
  have hD : 0 < D := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  refine ⟨D,A,K,hD,hA,L,loss,secondLoss,E,secondProfile,N,r,large,fun p => (cut p).2,?_⟩
  filter_upwards [built,eventually_positive_packet_seed_clock_budgets basis 5 5 le_rfl hD (by norm_num : (0:ℝ)≤1/100),
    eventually_reference_on_positive_outer_layers hD,eventually_outerManuscriptDerivativeOrder hD q₀ L large]
    with μ picked budget reference eligible
  intro X z S q radial signed
  obtain ⟨hμ,time,mono,unbounded,_,seed,first,h,trial,sol,step,frame,fourier,state,
    ⟨Rfirst,Rle,initial,initialHistory,increment⟩,same,literal,_,_,_⟩ := picked
  have small : radial 2 ≤ 1/8 := by
    have density := (budget time 2).2.2.1
    linarith only [density,Helmholtz.annularDensityThreshold_le_half]
  obtain ⟨stages,seedEq,firstEq,tail⟩ := h.exists_positive_outer_layers frame initial step small
  obtain ⟨w,measured⟩ := reference stages mono unbounded (hFloor.trans (eligible.2.2 2).1)
  obtain ⟨ep,agrees,speed,range,unique⟩ := (endpointState_iff_unique_extension_with_uniform_bound measured.lifespan.1).mp measured.endpoint
  refine ⟨hμ,stages,h,w,ep,tail,seedEq.symm ▸ fourier,seedEq.symm ▸ state,?_,?_,measured,agrees,speed,range,unique⟩
  · rw [seedEq,firstEq]
    refine ⟨Rfirst,Rle,initial,?_⟩
    cases retainFirstState with
    | false => exact initialHistory
    | true => exact ⟨initialHistory,increment⟩
  · dsimp only
    rw [firstEq,tail 0]
    exact ⟨trial,sol,same,literal⟩

end ChaplyginBlowup.Seed
