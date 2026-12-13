import ChaplyginBlowup.ActualThirdToFourthOuterLayerUpdate
import ChaplyginBlowup.PositivePacketNewtonAtManuscriptOrders
import ChaplyginBlowup.PositivePacketParentOnSeedClock

/-! Actual updates from the first through the fourth layer at the positive
orders of the manuscript schedule, on one physical history from the seed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Pay the startup for both preceding positive orders before choosing Mach.
Its price at the third packet is bounded by the original seed scale. -/
theorem exists_third_packet_startup_cost {D : ℝ} (hD : 0 < D) (q₀ : ℕ)
    {P : ℕ → ℕ → ℝ → Prop}
    (fixed : ∀ p q, q₀ ≤ p → p ≤ q → ∀ᶠ μ : ℝ in 𝓝[>] 0, P p q μ) :
    ∃ charge : ℕ → ℝ, ∀ p q, q₀ ≤ p → p ≤ q → ∀ {μ : ℝ}, 0 < μ →
      charge q ≤ (μ^(-1/D))^(1/4:ℝ) → P p q μ := by
  let mach (v : ℝ) := v^(-(4*D))
  have near : Tendsto mach atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_rpow_neg_atTop (mul_pos (by norm_num : (0:ℝ) < 4) hD),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    exact Real.rpow_pos_of_pos hv _
  obtain ⟨cost,paid⟩ := exists_outerPacket_local_cost_of_finite_earlier_orders q₀ (fun _ => 1)
    (Ready := fun p q v => P p q (mach v)) (fun q p hp hpq => near.eventually (fixed p q hp hpq))
  refine ⟨fun q => (cost q)^2,?_⟩
  intro p q hp hpq μ hμ enough
  let z := (μ^(-1/D))^(1/4:ℝ)
  have back : mach z = μ := calc
    _ = (μ^(-1/D))^((1/4:ℝ)*(-(4*D))) :=
      (Real.rpow_mul (Real.rpow_nonneg hμ.le _) _ _).symm
    _ = μ^((-1/D)*((1/4:ℝ)*(-(4*D)))) := (Real.rpow_mul hμ.le _ _).symm
    _ = μ := by rw [show (-1/D)*((1/4:ℝ)*(-(4*D))) = 1 by field_simp [hD.ne'],Real.rpow_one]
  exact back ▸ (paid q).2 p hp hpq z enough

set_option maxRecDepth 22000 in
/-- A seed and its first three layers, together with the measured inputs to
the fourth solver on exactly this third flow. -/
def ThirdParentForPrescribedFourth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (s η L Dinit K δ : ℝ) (q₂ q₃ : ℕ) (μ : ℝ) (keepSeedState : Bool := false) : Prop :=
  let X := μ^(-1/((s+11+s/η)*L))
  let z := X^(1/4:ℝ)
  let f := outerLayerFrequency z
  let S := 6*X^(-(498:ℝ))
  let C := 5*(2*(64*Real.exp 6+1)+3)
  ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
    (second : ExactOuterLayer μ z 2) (third : ExactOuterLayer μ z 3)
    (Z₂ Z₃ : SpaceTime → SoundState) (R₂ R₃ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
    (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((f 1)^(-(N₂:ℝ)+D₂)) q₂)
    (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) R₃ ((f 2)^(-(N₃:ℝ)+D₃)) q₃)
    (_step₃ : ExactOuterLayerUpdate q₃ outerPacketVelocityGradientCost (outerLayerRadialCost C z 2) second third)
    (Bflow : ℝ) (Φ : ℝ → Space ≃ₜ Space)
    (window : OuterParentOnNextWindow third second.nextPacketStop R₃ Bflow packetNextParentDerivativeCost Φ),
    seed.IsManuscriptSeed ∧ SeedInitialHistoryBudget keepSeedState s η Dinit μ (S/μ) seed.flow ∧
    first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
    Nonempty (ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first second) ∧
    second.flow = sol₂.flow ∧ third.flow = sol₃.flow ∧ third.target = second.nextPacketTarget ∧
    (∃ entry : PositivePacketParentOnSeedClock μ z S K
      (positivePacketRadialBudget basis bLin bStar hLin μ z S δ) (positivePacketCurvatureBudget μ z S) 2,
      entry.layer = third ∧ entry.radius = R₃ ∧ entry.stop = second.nextPacketStop ∧
      entry.particles = Φ ∧ S ∈ Icc (0:ℝ) 1) ∧
    ∀ (q N : ℕ) (D Cnew E Rexp allowance : ℝ),
      OuterPacketNewtonAtLayer basis bLin bStar hLin K 1 1 D Cnew E Rexp allowance q N z 2 →
      CorrectedOuterPacketOnParent third Φ window.solves.positiveTime R₃ K E D Cnew Rexp S allowance q N

set_option maxRecDepth 23000 in
set_option maxHeartbeats 20000000 in
theorem exists_third_parents_for_prescribed_fourth
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (keepSeedState : Bool := false) :
    ∃ L Dinit K : ℝ, 1 ≤ L ∧ 0 < Dinit ∧ 0 ≤ K ∧ 2*outerPositivePacketHessianCost ≤ K ∧
      ∀ q₂ q₃, 2 ≤ q₂ → 2 ≤ q₃ →
      ∀ᶠ μ : ℝ in 𝓝[>] 0, ThirdParentForPrescribedFourth basis bLin bStar hLin s η L Dinit K δ q₂ q₃ μ keepSeedState := by
  obtain ⟨L,Dinit,CH,hL,hi,hCH,start⟩ := exists_actual_fourth_packet_parent
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ (keepSeedState := keepSeedState)
  have hD := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have square := tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)
  let K := outerPositiveHistoryHessianCap CH
  refine ⟨L,Dinit,K,hL,hi,(add_nonneg hCH outerPacketHessianCost_pos.le).trans (le_max_left _ _),
    le_max_right _ _,?_⟩
  intro q₂ q₃ hq₂ hq₃
  obtain ⟨Cflow,_,parents⟩ := start q₂ q₃ hq₂ hq₃
  filter_upwards [parents zero_lt_one,(square.comp fast).eventually (eventually_positive_packet_successor_costs Cflow 1),
    (square.comp (square.comp fast)).eventually (eventually_first_child_activation_scales (ζ := 1) zero_lt_one),
    fast.eventually (eventually_outer_positive_activation_remainder (ζ := 1) zero_lt_one outerPacketVelocityGradientCost),
    eventually_outer_quarter_frequency_pays_mach_inverse hD zero_lt_one,fast.eventually (eventually_ge_atTop (3:ℝ)),
    eventually_positive_packet_seed_clock_budgets basis bLin bStar hLin hD hδ.le]
    with μ picked paid scales signed quarter large budgets
  let X := μ^(-1/((s+11+s/η)*L))
  let z := X^(1/4:ℝ)
  obtain ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ,
    hμ,hseed,initial,firstG,step₂,eq₂,eq₃,target,seedClock,inside,_,_,_,pressure₃,_,window,
    physical,_,_,velocity,slow,ray,_,_,geometry,bounds,flowId,compression⟩ := picked
  have center := bounds.center_on_next_window hμ scales step₃ window slow ray (signed hμ step₃ compression)
  have flowCost : Bflow ≤ 1+(outerFastScale z 2)^2 := by rw [flowId]; exact paid.1
  have parity (t : ℝ) (ht : t ∈ Icc (0:ℝ) third.nextPacketStop) (x : Space) :
      third.flow.ρ t (-x) = third.flow.ρ t x ∧ third.flow.v t (-x) = -third.flow.v t x := by
    rw [eq₃]
    exact sol₃.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
  have hAbs : 0 ≤ μ^2*((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
      outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3) := mul_nonneg (sq_nonneg μ) (add_nonneg
    (mul_nonneg (mul_nonneg (add_nonneg hCH outerPacketHessianCost_pos.le) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    (mul_nonneg (mul_nonneg (outerPacketHessianCostForGradient_pos outerPacketVelocityGradientCost_pos.le).le
      (Real.exp_nonneg _)) (Real.exp_nonneg _)))
  let S := 6*X^(-(498:ℝ))
  have time : S ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.rpow_nonneg hμ.le _) _),bounds.seed_time_le_one⟩
  have nested := (mul_le_mul_of_nonneg_left inside hμ.le).trans seedClock
  have hz : 3 ≤ z := large
  have oneZ := (by norm_num : (1:ℝ) ≤ 3).trans hz
  have ordered : outerShearSize z 1 ≤ outerShearSize z 2 :=
    Real.exp_le_exp.mpr (le_self_pow₀ oneZ (by decide : (2:ℕ) ≠ 0))
  have twice : 2*outerShearSize z 2 ≤ outerShearSize z 3 := (outer_positive_slow_gradient_scales hz (quarter 0).1 1).1
  have oldCap : CH+outerPacketHessianCost ≤ K := le_max_left _ _
  have normalized := positive_packet_absolute_hessian_step_le (n := 1)
    ((add_nonneg hCH outerPacketHessianCost_pos.le).trans oldCap) oldCap (le_max_right _ _)
    ((mul_le_mul_of_nonneg_left ordered zero_le_two).trans twice)
  have gradientCap : 64*Real.exp 6+3 ≤ outerPacketVelocityGradientCost := by
    unfold outerPacketVelocityGradientCost
    linarith only [Real.exp_pos 6]
  have firstCost : outerPacketSignedHessianCost μ z 1 ≤ outerPositivePacketHessianCharge μ z 1 := by
    unfold outerPacketSignedHessianCost outerPacketHessianCost outerPositivePacketHessianCharge
      outerPacketSignedHessianCostForGradient outerPacketHessianCostForGradient
    gcongr
  have sharp := pressure₃.history_at_charge.mono_bounds normalized (show
      1/2+S^2*(outerPacketSignedHessianCost μ z 1+outerPositivePacketHessianCharge μ z 2) ≤
        positivePacketCurvatureBudget μ z S 3 by
    unfold positivePacketCurvatureBudget
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg S))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    linarith only [firstCost,outerPositivePacketHessianCharge_nonneg μ z 0])
  let entry : PositivePacketParentOnSeedClock μ z S K
      (positivePacketRadialBudget basis bLin bStar hLin μ z S δ) (positivePacketCurvatureBudget μ z S) 2 :=
    { layer := third, stop := second.nextPacketStop, radius := R₃, flowCost := Bflow, particles := Φ
      window := window, clock := nested, radius_floor := bounds.radius_ge_one, radius_upper := bounds.radius_upper
      flow_upper := flowCost, activation := bounds.scheduledActivation, inverse_time := bounds.inverse_activation
      center := center, velocity := velocity, curvature := sharp
      physical := (window.ray_history_on_seed_clock sol₃ eq₃ hμ nested slow).1, ray := ray
      radial_envelope := bounds.radial.mono_budget (ENNReal.ofReal_le_ofReal (budgets time 3).1)
      parity := parity, geometry := geometry, couplings := bounds.coupling_history }
  refine ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ,window,
    hseed,initial,firstG,step₂,eq₂,eq₃,target,⟨entry,rfl,rfl,rfl,rfl,time⟩,?_⟩
  intro q N D Cnew E Rexp allowance correct
  exact correct hμ bounds.mach_le_one (quarter 2).1
    ((mul_le_mul_of_nonneg_left inside hμ.le).trans seedClock) bounds.seed_time_le_one
    bounds.radius_ge_one (by rw [one_mul]; exact bounds.radius_upper) (by rw [one_mul]; exact flowCost)
    window center velocity physical hAbs bounds.radial_nonneg bounds.density bounds.inverses bounds.radial parity geometry

set_option maxRecDepth 26000 in
set_option maxHeartbeats 22000000 in
/-- The second, third, and fourth corrections have the actual positive
orders q(1), q(2), q(3) of one schedule. On the chosen third particle
map the fourth trial also has exactly the scheduled truncation. The order
used to prepare the original first packet is fixed separately. -/
theorem exists_actual_fourth_newton_at_manuscript_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ allowance spatialShift Cgraph δword : ℝ}
    (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ) (share : 0 < allowance)
    (hShift : 0 ≤ spatialShift) (hGraph : 1 ≤ Cgraph) (hWord : 0 < δword)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) (q₀ : ℕ) (hq₀ : 2 ≤ q₀)
    (firstCutoff firstBase : ℕ → ℕ) (firstCost firstMajor : ℕ → ℝ)
    (firstPacket firstProfile : ℕ → ℕ → ℝ) :
    ∃ Lseed Dinit K : ℝ, 1 ≤ Lseed ∧ 0 < Dinit ∧ 0 ≤ K ∧ 2*outerPositivePacketHessianCost ≤ K ∧
    ∃ (loss Cnew E Rexp : ℕ → ℝ) (N : ℕ → ℕ) (Lpkt : ℕ → ℝ),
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
        let q := outerManuscriptDerivativeOrder z q₀ L
        let f := outerLayerFrequency z
        let S := 6*X^(-(498:ℝ))
        let Krad := 5*(2*(64*Real.exp 6+1)+3)
        let p := q 3
        0 < μ ∧ Monotone q ∧ Tendsto q atTop atTop ∧
        (∀ j, let k := q (j+1)
          OuterPacketNewtonAtLayer basis bLin bStar hLin K 1 1 (loss k) (Cnew k)
              (E k) (Rexp k) allowance k (N k) z j) ∧
        ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
          (second : ExactOuterLayer μ z 2) (third : ExactOuterLayer μ z 3) (fourth : ExactOuterLayer μ z 4)
          (Z₂ Z₃ Z₄ : SpaceTime → SoundState) (R₂ R₃ R₄ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
          (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((f 1)^(-(N₂:ℝ)+D₂)) (q 1))
          (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) R₃ ((f 2)^(-(N₃:ℝ)+D₃)) (q 2))
          (sol₄ : ClosedSeedNewtonSolution Z₄ third.nextPacketStop (5/4) R₄ ((f 3)^(-(N p:ℝ)+loss p)) p)
          (step₄ : ExactOuterLayerUpdate p outerPacketVelocityGradientCost (outerLayerRadialCost Krad z 3) third fourth)
          (Bflow : ℝ) (Φ₃ Φ₄ : ℝ → Space ≃ₜ Space)
          (window : OuterParentOnNextWindow third second.nextPacketStop R₃ Bflow packetNextParentDerivativeCost Φ₃),
          seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) seed.flow ∧
          first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
          Nonempty (ExactOuterLayerUpdate (q 1) (64*Real.exp 6+3) (outerLayerRadialCost Krad z 1) first second) ∧
          Nonempty (ExactOuterLayerUpdate (q 2) outerPacketVelocityGradientCost (outerLayerRadialCost Krad z 2) second third) ∧
          second.flow = sol₂.flow ∧ third.flow = sol₃.flow ∧ fourth.flow = sol₄.flow ∧
          third.target = second.nextPacketTarget ∧ fourth.target = third.nextPacketTarget ∧
          IsOuterPacketFiniteTrial third Φ₃ window.solves.positiveTime R₃ (E p) (N p) Z₄ ∧
          PacketRetainedWordsAtFrequency (N p) (r p) (E p*outerFastScale z 3) (f 3) δword ∧
          R₃ ≤ R₄ ∧ R₄ ≤ Real.exp ((outerFastScale z 3)^(3/2:ℝ)/4) ∧
          AntitoneOn step₄.envelope (Ioi 0) ∧ Measurable step₄.envelope ∧
          (let ν := (volume : Measure ℝ).restrict (Ioi 0)
           eLpNorm step₄.envelope 1 ν+(ENNReal.ofReal (S/μ))^(3/4:ℝ)*eLpNorm step₄.envelope 4 ν ≤
             ENNReal.ofReal (allowance*μ^2)) ∧
          PositivePacketHessianIncrement third fourth.flow ∧
          OuterParentOnNextWindow fourth third.nextPacketStop R₄ (Cnew p*(1+Real.log (f 3))) packetNextParentDerivativeCost Φ₄ := by
  obtain ⟨Lseed,Dinit,K,hL,hi,hK,curv,parents⟩ := exists_third_parents_for_prescribed_fourth
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  let D := (s+11+s/η)*Lseed
  have hD : 0 < D := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  obtain ⟨charge,useParent⟩ := exists_third_packet_startup_cost hD q₀
    (P := fun p q μ => ThirdParentForPrescribedFourth basis bLin bStar hLin s η Lseed Dinit K δ p q μ)
    (fun p q hp hpq => parents p q (hq₀.trans hp) ((hq₀.trans hp).trans hpq))
  let packet (p n : ℕ) := max (firstPacket p n) (charge p)
  obtain ⟨loss,Cnew,E,Rexp,N,sizes,Lpkt,cover,order,chosen⟩ := exists_positive_newton_at_manuscript_orders
    basis bLin bStar hLin K hD share hShift hGraph hWord q₀ hq₀
    firstCutoff firstBase firstCost firstMajor packet firstProfile
    (First := fun _ _ μ => 0 < μ) (fun _ _ _ _ => self_mem_nhdsWithin)
  refine ⟨Lseed,Dinit,K,hL,hi,hK,curv,loss,Cnew,E,Rexp,N,Lpkt,?_,?_⟩
  · intro p
    obtain ⟨_,_,_,_,min₁,min₂,lossOrder⟩ := sizes p
    exact ⟨min₁,min₂,lossOrder,(le_max_left _ _).trans ((le_max_right _ _).trans (cover p))⟩
  intro base r C form L
  refine ⟨order,?_⟩
  filter_upwards [chosen] with μ picked
  intro X z q f S Krad p
  obtain ⟨hz,_,mono,limit,hμ,stages,solvers⟩ := picked
  have startup : charge (q 2) ≤ z := by
    have scale : Real.sqrt (Real.sqrt (outerFastScale z 2)) = z := by
      change Real.sqrt (Real.sqrt ((z^2)^2)) = z
      rw [Real.sqrt_sq (sq_nonneg z),Real.sqrt_sq (zero_le_two.trans hz)]
    exact (le_max_right (firstPacket (q 2) (N (q 2))) _).trans
      ((stages 2).2.1.trans ((stages 2).2.2.1.trans_eq scale))
  have pack := useParent (q 1) (q 2) (solvers 0).1 (mono (by decide : 1 ≤ 2)) hμ startup
  obtain ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ₃,window,
    hseed,initial,firstG,step₂,eq₂,eq₃,target,_,applyFourth⟩ := pack
  have physical := applyFourth p (N p) (loss p) (Cnew p) (E p) (Rexp p) allowance (solvers 2).2.1
  obtain ⟨Z₄,R₄,fourth,sol₄,step₄,Φ₄,literal,eq₄,target₄,_,radius,upper,anti,meas,mixed,hess,slab⟩ :=
    physical.exact_update
  exact ⟨hμ,mono,limit,fun j => (solvers j).2.1,
    seed,first,second,third,fourth,Z₂,Z₃,Z₄,R₂,R₃,R₄,D₂,D₃,N₂,N₃,sol₂,sol₃,sol₄,step₄,
    Bflow,Φ₃,Φ₄,window,hseed,initial,firstG,step₂,⟨step₃⟩,eq₂,eq₃,eq₄,target,target₄,literal,
    (stages 3).2.2.2,radius,upper.trans (solvers 2).2.2.2.2,anti,meas,mixed,hess (hq₀.trans (solvers 2).1),slab⟩

end ChaplyginBlowup.Seed
