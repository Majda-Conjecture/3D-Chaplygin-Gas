import ChaplyginBlowup.ActualThirdPacketForwardGeometry
import ChaplyginBlowup.PositivePacketParentOnSeedClock
import ChaplyginBlowup.PositivePacketNewtonAtManuscriptOrders

/-! The physical second packet at a specified truncation, on the clock of
its original seed, with the data needed to continue from that very packet. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Enlarge the history Hessian allowance without changing the amplitude or the ray. -/
theorem IsOuterPacketAmplitudeFamily.mono_hessian_cost
    {μ z H K : ℝ} {n : ℕ} {layer : ExactOuterLayer μ z n} {Φ : ℝ → Space ≃ₜ Space}
    {hL : 0 < μ*layer.target} {m₀ : Space} {hn : m₀ ≠ 0}
    {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space}
    (a : IsOuterPacketAmplitudeFamily layer Φ H hL m₀ hn ξ u)
    (larger : H ≤ K) (shear : 0 ≤ outerShearSize z n) :
    IsOuterPacketAmplitudeFamily layer Φ K hL m₀ hn ξ u := by
  let C := outerPacketHistoryActionCost H
  let D := outerPacketHistoryActionCost K
  have cd : C ≤ D := mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt larger)) (by norm_num)
  have hc : 0 ≤ C := zero_le_one.trans (one_le_outerPacketHistoryActionCost H)
  have hd : 0 ≤ D := hc.trans cd
  have size : 8*(C+1)*(4*C*(C+1)+1) ≤ 8*(D+1)*(4*D*(D+1)+1) := by gcongr
  have center : 8*(C+1)^2 ≤ 8*(D+1)^2 := by gcongr
  exact ⟨a.endpoint_size.trans (div_le_div_of_nonneg_right size shear),a.center_tangent,
    (neg_le_neg center).trans a.center_lower,a.center_upper,a.path⟩

/-- The literal finite trial and its corrected flow at the requested order
and cutoff. The second layer carries the full input for its own successor. -/
def SecondParentAtCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (s η L A K δ loss profileCost : ℝ) (q₁ q N : ℕ) (μ : ℝ) : Prop :=
  let X := μ^(-1/((s+11+s/η)*L))
  let z := X^(1/4:ℝ)
  let S := 6*X^(-(498:ℝ))
  let C := 5*(2*(64*Real.exp 6+1)+3)
  ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
    (entry : PositivePacketParentOnSeedClock μ z S K (positivePacketRadialBudget basis bLin bStar hLin μ z S δ)
      (positivePacketCurvatureBudget μ z S) 1) (trial : SpaceTime → SoundState)
    (sol : ClosedSeedNewtonSolution trial first.nextPacketStop (5/4) entry.radius
      ((outerLayerFrequency z 1)^(-(N:ℝ)+loss)) q)
    (step : ExactOuterLayerUpdate q (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first entry.layer),
    seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (A*μ^(1/(1+η):ℝ)) seed.flow ∧
    SeedMachStateBound (S/μ) μ A seed.flow ∧ first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
    entry.layer.flow = sol.flow ∧ SecondNewtonFiniteTrialOnFirstParent first N entry.radius profileCost trial ∧
    (∃ Rfirst, Rfirst ≤ entry.radius ∧ FixedOrderFirstNewtonOnSeed q₁ bLin seed first Rfirst ∧
      FirstPacketInitialHistoryAtOrder q₁ (outerLayerFrequency z 0) seed.flow first.flow ∧
      FirstPacketStateIncrementOnSeed seed.flow first.flow ((outerSlowWidth z 0+6*outerSlowWidth z 1)/μ) μ) ∧
    entry.stop = first.nextPacketStop ∧ entry.layer.target = first.nextPacketTarget ∧
    AntitoneOn step.envelope (Ioi 0) ∧ S ∈ Icc (0:ℝ) 1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
theorem exists_actual_second_parent_at_every_large_cutoff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) :
    ∃ L A K : ℝ, 1 ≤ L ∧ 0 < A ∧ 0 ≤ K ∧ 2*outerPositivePacketHessianCost ≤ K ∧
      ∀ q : ℕ, 2 ≤ q → ∃ (loss : ℝ) (minimum : ℕ),
        max 6 (max ⌈loss⌉₊ (⌈loss⌉₊+q+20)) ≤ minimum ∧
        ∀ N ≥ minimum, ∃ profileCost : ℝ, 1 ≤ profileCost ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
          SecondParentAtCutoff basis bLin bStar hLin s η L A K δ loss profileCost q₁ q N μ := by
  obtain ⟨cap,L,A,CH,hL,hA,hH,prepare⟩ := exists_actual_third_packet_forward_geometry_on_seed_clock_at_cutoff
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁ true true true
  let H := CH+outerPacketHessianCost
  let K := outerPositiveHistoryHessianCap CH
  have larger : H ≤ K := le_max_left _ _
  have hD := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have square := tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)
  refine ⟨L,A,K,hL,hA,(add_nonneg hH outerPacketHessianCost_pos.le).trans larger,le_max_right _ _,?_⟩
  intro q hq
  obtain ⟨loss,Cflow,minimum,_,order,atCutoff⟩ := prepare q hq
  refine ⟨loss,minimum,order,?_⟩
  intro N enough
  obtain ⟨profileCost,oneCost,atMach⟩ := atCutoff N enough
  refine ⟨profileCost,oneCost,?_⟩
  filter_upwards [atMach,self_mem_nhdsWithin,fast.eventually (eventually_positive_packet_successor_costs Cflow 1),
    (square.comp fast).eventually (eventually_first_child_activation_scales (ζ := 1) zero_lt_one),
    eventually_second_packet_activation_remainder_at_mach hD zero_lt_one (64*Real.exp 6+3),
    eventually_positive_packet_seed_clock_budgets basis bLin bStar hLin hD hδ.le,
    eventually_outer_material_packet_relative_size hD packetNextParentDerivativeCost_pos.le K]
    with μ picked pos paid scales signed budgets relative
  let X := μ^(-1/((s+11+s/η)*L))
  let z := X^(1/4:ℝ)
  let S := 6*X^(-(498:ℝ))
  have hμ : 0 < μ := pos
  obtain ⟨seed,first,next,R,Z,sol,step,Φ,frame,initial,firstG,⟨same,literal,firstPacket⟩,target,_,anti,
    window,radial,centerRay,pressure,velocity,_,_,_,_,clock,bounds,geometry⟩ := picked
  have time : S ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.rpow_nonneg hμ.le _) _),
    bounds.seed_time_le_one⟩
  have absLe : H*outerShearSize z 1*outerShearSize z 2 ≤ K*outerShearSize z 1*outerShearSize z 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right larger (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have slow := pressure.history.mono_bounds absLe le_rfl
  obtain ⟨physical,ray⟩ := window.ray_history_on_seed_clock sol same hμ clock slow
  have center := bounds.center_on_next_window hμ scales step window slow ray (signed step centerRay)
  have gradientCap : 64*Real.exp 6+3 ≤ outerPacketVelocityGradientCost := by
    unfold outerPacketVelocityGradientCost
    linarith only [Real.exp_pos 6]
  have firstCharge : outerPacketSignedHessianCost μ z 1 ≤ outerPositivePacketHessianCharge μ z 1 := by
    unfold outerPacketSignedHessianCost outerPacketHessianCost outerPositivePacketHessianCharge
      outerPacketSignedHessianCostForGradient outerPacketHessianCostForGradient
    gcongr
  have sharp := pressure.history_at_charge.mono_bounds absLe (show
      1/2+S^2*outerPacketSignedHessianCost μ z 1 ≤ positivePacketCurvatureBudget μ z S 2 by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg S))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    exact firstCharge.trans (le_add_of_nonneg_left (outerPositivePacketHessianCharge_nonneg μ z 0)))
  have reserve : ENNReal.ofReal (3*(cap:ℝ))+ENNReal.ofReal (δ*μ^2) ≤
      ENNReal.ofReal (positivePacketRadialBudget basis bLin bStar hLin μ z S δ 2) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) cap.property.1.le) (mul_nonneg hδ.le (sq_nonneg μ))]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (budgets time 2).1
    rw [bounds.selected_cap]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg μ))
  have parity (t : ℝ) (ht : t ∈ Icc (0:ℝ) next.nextPacketStop) (x : Space) :
      next.flow.ρ t (-x) = next.flow.ρ t x ∧ next.flow.v t (-x) = -next.flow.v t x := by
    rw [same]
    exact sol.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
  have past : μ*next.target ≤ 1 := (mul_le_mul_of_nonneg_left
    (window.advance.le.trans (window.target_before_stop.le.trans window.stop_inside.le)) hμ.le).trans (clock.trans time.2)
  obtain ⟨hτ,hn,ξ,u,family,_,_,_,_,_,wave,atTarget,data,F,F₁,W,W₁,geom,_⟩ := geometry
  have widened := family.mono_hessian_cost larger (Real.exp_nonneg _)
  obtain ⟨two,coeff,coordinate,size,difference⟩ := widened.history_label_bounds ray window hμ
    (Real.one_le_exp (sq_nonneg z)) bounds.inverse_activation past
  have sameGeometry : OuterPacketGeometricEstimates next Φ packetNextParentDerivativeCost K :=
    ⟨hτ,hn,ξ,u,widened,two,coeff,coordinate,size,difference,wave,atTarget,data,F,F₁,W,W₁,geom,
      relative 1 geom ray window coeff size⟩
  have firstHistory : OuterPacketCouplingHistory first := by
    refine ⟨![1,first.coupling],rfl,rfl,?_⟩
    intro i
    fin_cases i
    change |first.coupling/1-1| ≤ _
    simpa only [div_one] using bounds.coupling_steps.1
  let entry : PositivePacketParentOnSeedClock μ z S K
      (positivePacketRadialBudget basis bLin bStar hLin μ z S δ) (positivePacketCurvatureBudget μ z S) 1 :=
    { layer := next, stop := first.nextPacketStop, radius := R, flowCost := Cflow*(1+Real.log (outerLayerFrequency z 1))
      particles := Φ, window := window, clock := clock, radius_floor := bounds.radius_ge_one, radius_upper := bounds.radius_upper
      flow_upper := paid.1, activation := bounds.scheduledActivation step.nextTarget, inverse_time := bounds.inverse_activation
      center := center, velocity := velocity, curvature := sharp, physical := physical, ray := ray
      radial_envelope := radial.mono_budget reserve, parity := parity, geometry := sameGeometry
      couplings := firstHistory.on_successor bounds.coupling_steps.2 }
  exact ⟨seed,first,entry,Z,sol,step,frame,initial.1,initial.2,firstG,same,literal,firstPacket,rfl,target,anti,time⟩

end ChaplyginBlowup.Seed
