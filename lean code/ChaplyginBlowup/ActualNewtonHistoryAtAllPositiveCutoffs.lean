import ChaplyginBlowup.ActualSecondParentAtPrescribedCutoff
import ChaplyginBlowup.ActualPositiveNewtonHistoryAtMach

/-! At one Mach number every positive comparison uses the scheduled finite
trial, beginning with the update from the original first layer to the second. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Apply the mixed-time word estimate to the very means and oscillations
whose finite sum is corrected on this first parent. -/
theorem SecondNewtonFiniteTrialOnFirstParent.at_retained_words
    {μ z R E B δ : ℝ} {N k : ℕ} {first : ExactOuterLayer μ z 1} {trial : SpaceTime → SoundState}
    (genuine : SecondNewtonFiniteTrialOnFirstParent first N R E trial) (price : E ≤ B)
    (words : PacketRetainedWordsAtFrequency N k (B*outerFastScale z 1) (outerLayerFrequency z 1) δ) :
    SecondNewtonFiniteTrialOnFirstParent first N R E trial (some (k,δ)) := by
  obtain ⟨Φ,hT,initial,motion,H,hL,hn,ξ,u,D,F,F₁,W,W₁,family,geom,coeff,Ψ,g,Rmean,U,Ugrad,
    paths,floor,radius,one,grad,cap,amp,P,common,sum,_⟩ := genuine
  exact ⟨Φ,hT,initial,motion,H,hL,hn,ξ,u,D,F,F₁,W,W₁,family,geom,coeff,Ψ,g,Rmean,U,Ugrad,
    paths,floor,radius,one,grad,cap,amp,P,common,sum,
    words P one grad (cap.trans (mul_le_mul_of_nonneg_right price (sq_nonneg z))) common⟩

private theorem exists_seed_scale_threshold {D : ℝ} (hD : 0 < D) {P : ℝ → Prop}
    (small : ∀ᶠ μ : ℝ in 𝓝[>] 0, P μ) :
    ∃ price : ℝ, ∀ {μ : ℝ}, 0 < μ → price ≤ (μ^(-1/D))^(1/4:ℝ) → P μ := by
  obtain ⟨charge,paid⟩ := exists_third_packet_startup_cost hD 0
    (P := fun _ _ μ => P μ) (fun _ _ _ _ => small)
  exact ⟨charge 0,fun positive large => paid 0 0 le_rfl le_rfl positive large⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 18000000 in
/-- The first correction is prepared at the fixed order q₁. Starting with
the second physical packet, every trial has the joint manuscript order and
cutoff, including its retained profile words. All updates share the physical
layers, the original seed, and its closed time and Fourier budgets. -/
theorem exists_actual_newton_history_at_all_positive_cutoffs
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ allowance spatialShift Cgraph δword : ℝ}
    (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ) (share : 0 < allowance)
    (hShift : 0 ≤ spatialShift) (hGraph : 1 ≤ Cgraph) (hWord : 0 < δword)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (q₀ : ℕ) (hq₀ : 2 ≤ q₀)
    (firstCutoff firstBase : ℕ → ℕ) (firstCost firstMajor : ℕ → ℝ) (firstPacket firstProfile : ℕ → ℕ → ℝ) :
    ∃ Lseed A K : ℝ, 1 ≤ Lseed ∧ 0 < A ∧ 0 ≤ K ∧ 2*outerPositivePacketHessianCost ≤ K ∧
    ∃ (L loss secondLoss E secondProfile : ℕ → ℝ) (N r : ℕ → ℕ),
      (∀ p : ℕ, (p:ℝ) ≤ L p) ∧
      (∀ p, firstCutoff p ≤ N p ∧ 6 ≤ N p ∧ loss p+(p:ℝ)+20 ≤ N p ∧ secondLoss p+(p:ℝ)+20 ≤ N p) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/((s+11+s/η)*Lseed))
        let z := X^(1/4:ℝ)
        let S := 6*X^(-(498:ℝ))
        let q := outerManuscriptDerivativeOrder z q₀ L
        let radial := positivePacketRadialBudget basis bLin bStar hLin μ z S δ
        let signed := positivePacketCurvatureBudget μ z S
        let C := 5*(2*(64*Real.exp 6+1)+3)
        0 < μ ∧ S ∈ Icc (0:ℝ) 1 ∧ Monotone q ∧ Tendsto q atTop atTop ∧
        (∀ j, let p := q j
          (p:ℝ)+spatialShift*((N p:ℝ)+1) ≤ r p ∧ firstPacket p (N p) ≤ L p ∧
          L p ≤ Real.sqrt (Real.sqrt (outerFastScale z j)) ∧
          PacketRetainedWordsAtFrequency (N p) (r p) (E p*outerFastScale z j) (outerLayerFrequency z j) δword) ∧
        ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
          (h : PositivePacketNewtonHistory μ z S K radial signed q N loss E 1),
          let base := h.parent 1 le_rfl
          let p := q 1
          ∃ (trial : SpaceTime → SoundState)
            (sol : ClosedSeedNewtonSolution trial first.nextPacketStop (5/4) base.radius
              ((outerLayerFrequency z 1)^(-(N p:ℝ)+secondLoss p)) p)
            (step : ExactOuterLayerUpdate p (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first base.layer),
            seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (A*μ^(1/(1+η):ℝ)) seed.flow ∧
            SeedMachStateBound (S/μ) μ A seed.flow ∧
            (∃ Rfirst, Rfirst ≤ base.radius ∧ FixedOrderFirstNewtonOnSeed q₁ bLin seed first Rfirst ∧
              FirstPacketInitialHistoryAtOrder q₁ (outerLayerFrequency z 0) seed.flow first.flow ∧
              FirstPacketStateIncrementOnSeed seed.flow first.flow ((outerSlowWidth z 0+6*outerSlowWidth z 1)/μ) μ) ∧
            base.layer.flow = sol.flow ∧
            SecondNewtonFiniteTrialOnFirstParent first (N p) base.radius (secondProfile p) trial (some (r p,δword)) ∧
            base.stop = first.nextPacketStop ∧ base.layer.target = first.nextPacketTarget ∧ AntitoneOn step.envelope (Ioi 0) := by
  classical
  obtain ⟨Lseed,A,K,hL,hA,hK,hCharge,prepare⟩ :=
    exists_actual_second_parent_at_every_large_cutoff basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  let D := (s+11+s/η)*Lseed
  have hD : 0 < D := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  choose secondLoss minimum gap build using fun p : ℕ => prepare (max 2 p) (le_max_left _ _)
  choose profileCost oneCost atMach using fun p n : ℕ => build p (max (minimum p) n) (le_max_left _ _)
  choose price paid using fun p n : ℕ => exists_seed_scale_threshold hD (atMach p n)
  let cutoff (p : ℕ) := max (firstCutoff p) (minimum p)
  let cost (p : ℕ) := max (firstCost p) (secondLoss p)
  let packet (p n : ℕ) := max (firstPacket p n) (price p n)
  let profile (p n : ℕ) := max (firstProfile p n) (profileCost p n)
  obtain ⟨loss,Cnew,E,Rexp,N,sizes,Lpkt,_,order,selected⟩ := exists_positive_newton_at_manuscript_orders
    basis bLin bStar hLin K hD share hShift hGraph hWord q₀ hq₀ cutoff firstBase cost firstMajor packet profile
    (First := fun _ _ μ => 0 < μ) (fun _ _ _ _ => self_mem_nhdsWithin) (includeProfileCost := true)
  have enough (p : ℕ) : minimum p ≤ N p := (le_max_right _ _).trans (sizes p).2.2.2.2.1
  have paidLoss (p : ℕ) : secondLoss p+(p:ℝ)+20 ≤ (N p:ℝ) := calc
    _ ≤ (⌈secondLoss p⌉₊:ℝ)+(max 2 p:ℕ)+20 :=
      add_le_add (add_le_add (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))) le_rfl
    _ ≤ _ := by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((gap p).trans (enough p))) :
      ⌈secondLoss p⌉₊+max 2 p+20 ≤ N p)
  let r (p : ℕ) := outerPacketProfileReadoutOrder (max (firstBase p) (max (p+6) (max (bStar+6) (bLin+10)))) p (N p) spatialShift
  refine ⟨Lseed,A,K,hL,hA,hK,hCharge,_,loss,secondLoss,E,fun p => profileCost p (N p),N,r,order,?_,?_⟩
  · intro p
    obtain ⟨_,_,_,_,cut,six,tail⟩ := sizes p
    exact ⟨(le_max_left _ _).trans cut,six,tail,paidLoss p⟩
  filter_upwards [selected,eventually_advance_positive_packet_on_seed_clock basis bLin bStar hLin hD hδ.le hK hCharge]
    with μ chosen advance
  intro X z S q radial signed C
  obtain ⟨hz,_,mono,unbounded,hμ,words,solvers⟩ := chosen
  have affordable : price (q 1) (N (q 1)) ≤ z := by
    have cap := (le_max_right (firstPacket (q 1) (N (q 1))) _).trans
      ((words 1).2.1.trans (words 1).2.2.1)
    change _ ≤ Real.sqrt (Real.sqrt (z^2)) at cap
    rw [Real.sqrt_sq (zero_le_two.trans hz)] at cap
    exact cap.trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_two.trans hz)))
  have root := paid (q 1) (N (q 1)) hμ affordable
  rw [max_eq_right (hq₀.trans (solvers 0).1),max_eq_right (enough (q 1))] at root
  obtain ⟨seed,first,entry,trial,sol,step,frame,fourier,state,_,same,literal,initial,stop,target,anti,time⟩ := root
  obtain ⟨history,beginAt⟩ := PositivePacketNewtonHistory.exists_from_parent (q := q) (N := N) (loss := loss) (E := E) entry
    (fun j parent => by
      obtain ⟨eligible,solver,flowCap,radiusCap,quarter⟩ := solvers j
      exact advance time parent (hq₀.trans eligible) (sizes (q (j+1))).2.2.2.2.2.2 solver flowCap radiusCap quarter)
  refine ⟨hμ,time,mono,unbounded,?_,seed,first,history,?_⟩
  · intro j p
    obtain ⟨shift,priceAt,scale,atFreq⟩ := words j
    refine ⟨shift,(le_max_left _ _).trans priceAt,scale,?_⟩
    intro T a R M normal support old φ amp lead P U Ugrad one grad top common
    have scalePos := zero_le_one.trans ((one_le_two.trans hz).trans (initial_scale_le_outerFastScale (one_le_two.trans hz) j))
    exact atFreq P one grad (top.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) scalePos)) common
  · dsimp only
    subst entry
    have fit : profileCost (q 1) (N (q 1)) ≤ max (profile (q 1) (N (q 1))) (E (q 1)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨trial,sol,step,frame,fourier,state,initial,same,literal.at_retained_words fit (words 1).2.2.2,stop,target,anti⟩

end ChaplyginBlowup.Seed
