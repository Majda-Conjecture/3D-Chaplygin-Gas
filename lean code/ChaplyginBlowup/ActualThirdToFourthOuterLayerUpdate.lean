import ChaplyginBlowup.ActualThirdPacketPressureOnSeedClock
import ChaplyginBlowup.FourthPacketNewtonOnCorrectedParent

/-! Fourth Newton correction on the third exact flow constructed from the physical seed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
/-- At each prescribed triple of finite orders, construct the fourth exact
solution from the third on its own window. The fourth error and its physical
update refer to the literal finite expansion on the third particle flow. -/
theorem exists_actual_third_to_fourth_outer_layer_update
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η δ : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hδ : 0 < δ)
    (q₁ bLin b₁ bStar : ℕ) (hsq : s < (q₁:ℝ)) (hLin : 5 ≤ bLin)
    (hb : bLin+10 ≤ b₁) (hq₁ : q₁+4 ≤ b₁) :
    ∃ L Dinit : ℝ, 1 ≤ L ∧ 0 < Dinit ∧
    ∀ q₂ q₃ q₄ : ℕ, 2 ≤ q₂ → 2 ≤ q₃ → 1 ≤ q₄ → ∀ {allowance : ℝ}, 0 < allowance →
    ∃ D₄ Cnew Ecap Rexp : ℝ, ∃ N₄ : ℕ, D₄+(q₄:ℝ)+20 ≤ N₄ ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/((s+11+s/η)*L)))^(1/4:ℝ)
      let C := 5*(2*(64*Real.exp 6+1)+3)
      let f := outerLayerFrequency z
      ∃ (seed : ExactOuterLayer μ z 0) (first : ExactOuterLayer μ z 1)
        (second : ExactOuterLayer μ z 2) (third : ExactOuterLayer μ z 3) (fourth : ExactOuterLayer μ z 4)
        (Z₂ Z₃ Z₄ : SpaceTime → SoundState) (R₂ R₃ R₄ D₂ D₃ : ℝ) (N₂ N₃ : ℕ)
        (sol₂ : ClosedSeedNewtonSolution Z₂ first.nextPacketStop (5/4) R₂ ((f 1)^(-(N₂:ℝ)+D₂)) q₂)
        (sol₃ : ClosedSeedNewtonSolution Z₃ second.nextPacketStop (5/4) R₃ ((f 2)^(-(N₃:ℝ)+D₃)) q₃)
        (sol₄ : ClosedSeedNewtonSolution Z₄ third.nextPacketStop (5/4) R₄ ((f 3)^(-(N₄:ℝ)+D₄)) q₄)
        (step₄ : ExactOuterLayerUpdate q₄ outerPacketVelocityGradientCost (outerLayerRadialCost C z 3) third fourth)
        (Bflow : ℝ) (Φ₃ Φ₄ : ℝ → Space ≃ₜ Space)
        (window : OuterParentOnNextWindow third second.nextPacketStop R₃ Bflow packetNextParentDerivativeCost Φ₃),
        0 < μ ∧ seed.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) seed.flow ∧
        first.parentGradient = μ⁻¹ • fderiv ℝ (seed.flow.v first.target) 0 ∧
        Nonempty (ExactOuterLayerUpdate q₂ (64*Real.exp 6+3) (outerLayerRadialCost C z 1) first second) ∧
        Nonempty (ExactOuterLayerUpdate q₃ outerPacketVelocityGradientCost (outerLayerRadialCost C z 2) second third) ∧
        second.flow = sol₂.flow ∧ third.flow = sol₃.flow ∧ fourth.flow = sol₄.flow ∧
        third.target = second.nextPacketTarget ∧ fourth.target = third.nextPacketTarget ∧
        IsOuterPacketFiniteTrial third Φ₃ window.solves.positiveTime R₃ Ecap N₄ Z₄ ∧
        R₃ ≤ R₄ ∧ R₄ ≤ Real.exp (Rexp*(outerFastScale z 2)^2) ∧
        AntitoneOn step₄.envelope (Ioi 0) ∧ Measurable step₄.envelope ∧
        (let ν := (volume : Measure ℝ).restrict (Ioi 0)
         let T := 6*(μ^(-1/((s+11+s/η)*L)))^(-(498:ℝ))/μ
         eLpNorm step₄.envelope 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm step₄.envelope 4 ν ≤
           ENNReal.ofReal (allowance*μ^2)) ∧
        (2 ≤ q₄ → PositivePacketHessianIncrement third fourth.flow) ∧
        OuterParentOnNextWindow fourth third.nextPacketStop R₄ (Cnew*(1+Real.log (f 3))) packetNextParentDerivativeCost Φ₄ := by
  obtain ⟨L,Dinit,CH,hL,hi,hCH,start⟩ := exists_actual_fourth_packet_parent
    basis hs hη hδ q₁ bLin b₁ bStar hsq hLin hb hq₁
  have hD := mul_pos (add_pos (by linarith only [hs] : 0 < s+11)
    (div_pos (by linarith only [hs] : 0 < s) hη)) (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have square := tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)
  let K := outerPositiveHistoryHessianCap CH
  refine ⟨L,Dinit,hL,hi,?_⟩
  intro q₂ q₃ q₄ hq₂ hq₃ hq₄ allowance share
  obtain ⟨Cflow,floorC,parents⟩ := start q₂ q₃ hq₂ hq₃
  obtain ⟨D₄,Cnew,Ecap,Rexp,N₄,order,solve⟩ := exists_corrected_outer_packet_on_parent basis
    bLin bStar hLin K Cflow 1 (zero_le_one.trans floorC) zero_le_one q₄ hq₄ allowance share
  refine ⟨D₄,Cnew,Ecap,Rexp,N₄,order,?_⟩
  filter_upwards [parents share,fast.eventually solve,
    (square.comp (square.comp fast)).eventually (eventually_first_child_activation_scales (ζ := 1) zero_lt_one),
    fast.eventually (eventually_outer_positive_activation_remainder (ζ := 1) zero_lt_one outerPacketVelocityGradientCost),
    eventually_outer_quarter_frequency_pays_mach_inverse hD zero_lt_one] with μ picked correct scales signed quarter
  intro z C f
  obtain ⟨seed,first,second,third,Z₂,Z₃,R₂,R₃,D₂,D₃,N₂,N₃,sol₂,sol₃,step₃,Bflow,Φ₃,
    hμ,hseed,initial,firstG,step₂,eq₂,eq₃,target,seedClock,inside,_,_,_,_,_,window,
    physical,_,_,velocity,slow,ray,_,_,geometry,bounds,flowId,compression⟩ := picked
  have center := bounds.center_on_next_window hμ scales step₃ window slow ray (signed hμ step₃ compression)
  have flowCost : Bflow ≤ Cflow*(1+(outerFastScale z 2)^2) := by
    rw [flowId]
    simpa only [max_eq_left (zero_le_one.trans floorC)] using
      outer_packet_flow_cost_le_square (z := z) (n := 2) Cflow ((by norm_num : (1:ℝ) ≤ 3).trans scales.1)
  have parity (t : ℝ) (ht : t ∈ Icc (0:ℝ) third.nextPacketStop) (x : Space) :
      third.flow.ρ t (-x) = third.flow.ρ t x ∧ third.flow.v t (-x) = -third.flow.v t x := by
    rw [eq₃]
    exact sol₃.reflection ⟨t,ht.1,ht.2.trans window.stop_inside.le⟩ x
  have hAbs : 0 ≤ μ^2*((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
      outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3) := mul_nonneg (sq_nonneg μ) (add_nonneg
    (mul_nonneg (mul_nonneg (add_nonneg hCH outerPacketHessianCost_pos.le) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    (mul_nonneg (mul_nonneg (outerPacketHessianCostForGradient_pos outerPacketVelocityGradientCost_pos.le).le (Real.exp_nonneg _)) (Real.exp_nonneg _)))
  have built := correct (j := 2) hμ bounds.mach_le_one (quarter 2).1
    ((mul_le_mul_of_nonneg_left inside hμ.le).trans seedClock) bounds.seed_time_le_one
    bounds.radius_ge_one (by rw [one_mul]; exact bounds.radius_upper) flowCost
    window center velocity physical hAbs bounds.radial_nonneg bounds.density bounds.inverses bounds.radial parity geometry
  obtain ⟨Z₄,R₄,fourth,sol₄,step₄,Φ₄,literal,eq₄,time₄,_,radius,upper,anti,meas,mixed,curvature,next⟩ := built.exact_update
  exact ⟨seed,first,second,third,fourth,Z₂,Z₃,Z₄,R₂,R₃,R₄,D₂,D₃,N₂,N₃,sol₂,sol₃,sol₄,step₄,
    Bflow,Φ₃,Φ₄,window,hμ,hseed,initial,firstG,step₂,⟨step₃⟩,eq₂,eq₃,eq₄,target,time₄,literal,
    radius,upper,anti,meas,mixed,curvature,next⟩

end ChaplyginBlowup.Seed
