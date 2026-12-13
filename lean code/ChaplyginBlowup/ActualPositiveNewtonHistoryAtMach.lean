import ChaplyginBlowup.ActualFourthNewtonAtManuscriptOrder

/-! Construct the whole positive Newton history from an actual third packet,
at one Mach number and along one prescribed sequence of orders. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 20000 in
/-- All positive parents from a given index, with a measured physical Newton
correction between each consecutive pair. Parent index `j` carries physical
layer `j+1` throughout the original history. -/
structure PositivePacketNewtonHistory (μ z S K : ℝ) (radial signed : ℕ → ℝ)
    (q N : ℕ → ℕ) (loss E : ℕ → ℝ) (start : ℕ) where
  parent : ∀ j, start ≤ j → PositivePacketParentOnSeedClock μ z S K radial signed j
  advance : ∀ j (hj : start ≤ j), let p := q (j+1)
    PositivePacketNewtonSuccessor p (N p) (loss p) (E p) (parent j hj) (parent (j+1) (Nat.le_succ_of_le hj))

/-- Successive choices take the parent actually constructed at the preceding
stage. A chosen first or third layer can be passed without making a new choice. -/
theorem PositivePacketNewtonHistory.exists_from_parent
    {μ z S K : ℝ} {radial signed loss E : ℕ → ℝ} {q N : ℕ → ℕ} {start : ℕ}
    (root : PositivePacketParentOnSeedClock μ z S K radial signed start)
    (step : ∀ j (parent : PositivePacketParentOnSeedClock μ z S K radial signed j),
      ∃ next : PositivePacketParentOnSeedClock μ z S K radial signed (j+1),
        let p := q (j+1)
        PositivePacketNewtonSuccessor p (N p) (loss p) (E p) parent next) :
    ∃ h : PositivePacketNewtonHistory μ z S K radial signed q N loss E start, h.parent start le_rfl = root := by
  let P := PositivePacketParentOnSeedClock μ z S K radial signed
  let next {j : ℕ} (_ : start ≤ j) (current : P j) : P (j+1) := (step j current).choose
  let parents (j : ℕ) (hj : start ≤ j) : P j :=
    Nat.leRec (motive := fun k _ => P k) root (@next) hj
  have follow (j : ℕ) (hj : start ≤ j) : parents (j+1) (Nat.le_succ_of_le hj) = next hj (parents j hj) :=
    Nat.leRec_succ (motive := fun k _ => P k) root (@next) hj
  exact ⟨⟨parents,fun j hj => (follow j hj).symm ▸ (step j (parents j hj)).choose_spec⟩,
    Nat.leRec_self root (@next)⟩

set_option maxRecDepth 28000 in
set_option maxHeartbeats 26000000 in
/-- From one manuscript seed obtain the actual second and third updates and
every subsequent Newton correction. The starting first packet is prepared at
the fixed order q₁. From the first positive comparison on, all retained
orders are those of the same manuscript schedule. From the third parent on,
the actual finite trial uses its prescribed cutoff as well. -/
theorem exists_actual_positive_newton_history_at_manuscript_orders
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ allowance spatialShift Cgraph δword : ℝ}
    (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ) (share : 0 < allowance)
    (hShift : 0 ≤ spatialShift) (hGraph : 1 ≤ Cgraph) (hWord : 0 < δword)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (q₀ : ℕ) (hq₀ : 2 ≤ q₀)
    (firstCutoff firstBase : ℕ → ℕ) (firstCost firstMajor : ℕ → ℝ)
    (firstPacket firstProfile : ℕ → ℕ → ℝ) (keepSeedState : Bool := false) :
    ∃ Lseed Dinit K : ℝ, 1 ≤ Lseed ∧ 0 < Dinit ∧ 0 ≤ K ∧ 2*outerPositivePacketHessianCost ≤ K ∧
    ∃ (loss Cnew E : ℕ → ℝ) (N : ℕ → ℕ) (Lpkt : ℕ → ℝ),
      (∀ p, firstCutoff p ≤ N p ∧ 6 ≤ N p ∧ loss p+(p:ℝ)+20 ≤ N p ∧ firstPacket p (N p) ≤ Lpkt p) ∧
      let base p := max (firstBase p) (max (p+6) (max (bStar+6) (bLin+10)))
      let r p := outerPacketProfileReadoutOrder (base p) p (N p) spatialShift
      let C p := max (firstCost p) (max (Cnew p) (loss p))
      let form p := outerProfileFormExponent (r p) (N p) spatialShift
        (finiteProfileTerminalLevel Cgraph (max 1 (firstMajor p)) (N p) 101) 1
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      (∀ p : ℕ, (p:ℝ) ≤ L p) ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/((s+11+s/η)*Lseed))
        let z := X^(1/4:ℝ)
        let S := 6*X^(-(498:ℝ))
        let q := outerManuscriptDerivativeOrder z q₀ L
        let f := outerLayerFrequency z
        let Krad := 5*(2*(64*Real.exp 6+1)+3)
        let radial := positivePacketRadialBudget basis bLin bStar hLin μ z S δ
        let signed := positivePacketCurvatureBudget μ z S
        0 < μ ∧ S ∈ Icc (0:ℝ) 1 ∧ Monotone q ∧ Tendsto q atTop atTop ∧
        (∀ j, let p := q j
          PacketRetainedWordsAtFrequency (N p) (r p) (E p*outerFastScale z j) (f j) δword) ∧
        ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1) (second : ExactOuterLayer μ z 2)
          (h : PositivePacketNewtonHistory μ z S K radial signed q N loss E 2)
          (Z₂ Z₃ : SpaceTime → SoundState) (R₂ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
          (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((f 1)^(-(N₂:ℝ)+D₂)) (q 1))
          (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) (h.parent 2 le_rfl).radius
            ((f 2)^(-(N₃:ℝ)+D₃)) (q 2)),
          seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (S/μ) seed.flow ∧
          first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
          Nonempty (ExactOuterLayerUpdate (q 1) (64*Real.exp 6+3) (outerLayerRadialCost Krad z 1) first second) ∧
          Nonempty (ExactOuterLayerUpdate (q 2) outerPacketVelocityGradientCost
            (outerLayerRadialCost Krad z 2) second (h.parent 2 le_rfl).layer) ∧
          second.flow = sol₂.flow ∧ (h.parent 2 le_rfl).layer.flow = sol₃.flow ∧
          (h.parent 2 le_rfl).stop = second.nextPacketStop ∧ (h.parent 2 le_rfl).layer.target = second.nextPacketTarget := by
  obtain ⟨Lseed,Dinit,K,hL,hi,hK,hCharge,start⟩ := exists_third_parents_for_prescribed_fourth
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ (keepSeedState := keepSeedState)
  let D := (s+11+s/η)*Lseed
  have hD : 0 < D := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  obtain ⟨charge,paidStart⟩ := exists_third_packet_startup_cost hD q₀
    (P := fun p q μ => ThirdParentForPrescribedFourth basis bLin bStar hLin s η Lseed Dinit K δ p q μ keepSeedState)
    (fun p q hp hpq => start p q (hq₀.trans hp) ((hq₀.trans hp).trans hpq))
  let packet (p n : ℕ) := max (firstPacket p n) (charge p)
  obtain ⟨loss,Cnew,E,Rexp,N,sizes,Lpkt,cover,order,selected⟩ := exists_positive_newton_at_manuscript_orders
    basis bLin bStar hLin K hD share hShift hGraph hWord q₀ hq₀ firstCutoff firstBase firstCost firstMajor
    packet firstProfile (First := fun _ _ μ => 0 < μ) (fun _ _ _ _ => self_mem_nhdsWithin)
  refine ⟨Lseed,Dinit,K,hL,hi,hK,hCharge,loss,Cnew,E,N,Lpkt,?_,?_⟩
  · intro p
    obtain ⟨_,_,_,_,cut,six,enough⟩ := sizes p
    exact ⟨cut,six,enough,(le_max_left _ _).trans ((le_max_right _ _).trans (cover p))⟩
  intro base r C form L
  refine ⟨order,?_⟩
  filter_upwards [selected,eventually_advance_positive_packet_on_seed_clock basis bLin bStar hLin hD hδ.le hK hCharge]
    with μ chosen advance
  intro X z S q f Krad radial signed
  obtain ⟨hz,_,mono,limit,hμ,stages,solvers⟩ := chosen
  have startup : charge (q 2) ≤ z := by
    have scale : Real.sqrt (Real.sqrt (outerFastScale z 2)) = z := by
      change Real.sqrt (Real.sqrt ((z^2)^2)) = z
      rw [Real.sqrt_sq (sq_nonneg z),Real.sqrt_sq (zero_le_two.trans hz)]
    exact (le_max_right (firstPacket (q 2) (N (q 2))) _).trans
      ((stages 2).2.1.trans ((stages 2).2.2.1.trans_eq scale))
  obtain ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,_,_,_,
    hseed,initial,firstG,step₂,eq₂,eq₃,target,⟨entry,layer,radius,stop,_,time⟩,_⟩ :=
    paidStart (q 1) (q 2) (solvers 0).1 (mono (by decide : 1 ≤ 2)) hμ startup
  obtain ⟨history,beginAt⟩ := PositivePacketNewtonHistory.exists_from_parent
    (q := q) (N := N) (loss := loss) (E := E) entry (fun j parent => by
      obtain ⟨eligible,solver,flowCap,radiusCap,quarter⟩ := solvers j
      exact advance time parent (hq₀.trans eligible) (sizes (q (j+1))).2.2.2.2.2.2 solver flowCap radiusCap quarter)
  have baseLayer := (congrArg PositivePacketParentOnSeedClock.layer beginAt).trans layer
  have baseStop := (congrArg PositivePacketParentOnSeedClock.stop beginAt).trans stop
  have baseRadius := (congrArg PositivePacketParentOnSeedClock.radius beginAt).trans radius
  clear radius
  subst R₃
  exact ⟨hμ,time,mono,limit,fun j => (stages j).2.2.2,seed,first,second,history,Z₂,Z₃,R₂,D₂,D₃,N₂,N₃,
    sol₂,sol₃,hseed,initial,firstG,step₂,baseLayer.symm ▸ ⟨step₃⟩,eq₂,
    (congrArg ExactOuterLayer.flow baseLayer).trans eq₃,baseStop,(congrArg ExactOuterLayer.target baseLayer).trans target⟩

end ChaplyginBlowup.Seed
