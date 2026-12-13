import ChaplyginBlowup.FirstPacketClosedStateIncrement
import ChaplyginBlowup.FirstCorrectedChildStateMargin
import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale
import ChaplyginBlowup.OuterStageLogFrequency
import ChaplyginBlowup.OuterMachQuarterFrequency
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! Uniform closed-window state change of the fixed-order first Newton child.
The finite phase graph and its correction come from the specified child. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem first_quarter_pays_state_increment {μ Y f : ℝ}
    (hμ : 0 < μ) (mach : μ⁻¹ ≤ Y) (two : 2 ≤ Y) (frequency : Y^4 = f) :
    Y*f⁻¹+f⁻¹ ≤ μ^2 := by
  have hy : 0 < Y := zero_lt_two.trans_le two
  have hμY := (inv_le_iff_one_le_mul₀' hμ).mp mach
  have sq : 1 ≤ (μ*Y)^2 := one_le_pow₀ hμY
  have pay : Y+1 ≤ μ^2*f := calc
    _ ≤ Y+Y := add_le_add le_rfl (one_le_two.trans two)
    _ ≤ Y^2 := by nlinarith only [mul_le_mul_of_nonneg_right two hy.le]
    _ ≤ (μ*Y)^2*Y^2 := le_mul_of_one_le_left (sq_nonneg _) sq
    _ = μ^2*f := by rw [← frequency]; ring
  calc
    _ = (Y+1)*f⁻¹ := by ring
    _ ≤ _ := (mul_inv_le_iff₀ (frequency ▸ pow_pos hy 4)).mpr pay

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 18000000 in
theorem eventually_first_packet_closed_state_increment_on_newton_child {D : ℝ} (hD : 0 < D)
    (q N : ℕ) (price : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let f := outerLayerFrequency z 0
      ∀ {seed : ExactOuterLayer μ z 0} {first : ExactOuterLayer μ z 1}
        {K R Rmean U Pparent P₀ ε Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
        {bLin b : ℕ} {hb : 6 ≤ b} {hμ : 0 < μ} {hf : 1 ≤ f} {hR : 1 ≤ R}
        (ray : FirstOuterRayPhysicalFlow μ S (Real.exp (-8*z)) K (Function.uncurry seed.flow.v)),
        ray.data.hchild = outerShearSize z 1 → U ≤ price*z →
        IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀
          (Real.exp (z^(3/2:ℝ)/4)) ε X Ch εsolver Csolver Bphys γ Cq Dq first →
        FirstPacketStateIncrementOnSeed seed.flow first.flow (S/μ) μ := by
  let C : ℝ := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have Cnon : 0 ≤ C := by dsimp only [C]; positivity
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hD))
  have orderGrow := (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp grow
  filter_upwards [grow.eventually (eventually_ge_atTop (16:ℝ)),
    orderGrow.eventually (eventually_ge_atTop ((4*C)*price)),
    eventually_outer_quarter_frequency_pays_mach_inverse hD (zero_lt_one : (0:ℝ)<1)]
    with μ large selected quarter
  intro X z S f seed first K R Rmean U Pparent P₀ ε Ch εsolver Csolver
    Bphys γ Cq Dq bLin b hb hμ hf hR ray height profile cert
  have hz : 16 ≤ z := large
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans hz
  let Y := Real.exp (z^(3/2:ℝ)/4)
  obtain ⟨mach,hY,frequency,_,tail⟩ := quarter 0
  have two : 2 ≤ Y := by
    have h : 8 ≤ 1*Y := (div_le_iff₀ (Real.exp_pos _)).mp tail
    linarith only [h]
  have pay := first_quarter_pays_state_increment (Y := Y) (f := f) hμ mach two frequency
  have costPay := outer_log_frequency_pays_scheduled_cost (z := z) 0 hz₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) Cnon) profile le_rfl selected
  have peak : 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀ ≤ 1 := by
    rw [ray.amplitude_radius,height]
    change 8*Real.exp 6*Real.exp (-8*z)*Real.exp z/ray.data.s₀ ≤ 1
    apply (div_le_iff₀ ray.data.ray_scale_pos).mpr
    rw [one_mul]
    calc
      _ = Real.exp (Real.log 16+6-7*z)/2 := by
        rw [show Real.log 16+6-7*z = Real.log 16+6+(-8*z)+z by ring,
          Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<16)]
        ring
      _ ≤ 1/2 := div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
        (by linarith only [hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)])) (by norm_num)
      _ ≤ _ := ray.initial_scale_lower
  obtain ⟨_,_,_,_,_,_,_,_,packet⟩ := cert
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,_,P,_,_,common,atSum,_,_,_,_⟩ := packet
  obtain ⟨correction,same,cutoff⟩ := atSum.2.closed_newton_solution_on_field
  have hN : 2 ≤ N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,six,_⟩ := atSum.2
    exact (by decide : 2 ≤ 6).trans six
  have one : 1 ≤ U := (le_add_of_nonneg_right P.exponent_nonneg).trans common.1
  have caps := (P.stateCaps_le_exp_of_commonCost (Peak := 1) one zero_le_one
    (Real.one_le_exp (zero_le_one.trans one)) common le_rfl).2.2.2.2 hf costPay
  have finiteCost := caps.2.2.2.1
  change _ ≤ Real.exp (Real.log f/4) at finiteCost
  rw [show Real.log f = z^(3/2:ℝ) from Real.log_exp _] at finiteCost
  have error : f^(-(N:ℝ)+Dq) ≤ f⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by linarith only [cutoff,Nat.cast_nonneg (α := ℝ) q])
  intro t x
  let A : SoundState := (first.flow.v t x,(first.flow.ρ t x)⁻¹)
  let B : SoundState := (seed.flow.v t x,(seed.flow.ρ t x)⁻¹)
  let G := (fun i => P.mean i (t,x)+P.oscillation i (phaseGraph f
    (fun w => innerSL ℝ (EulerPacketCrossProduct.cross (axis 0) (axis 1)) ((ray.maps w.1).symm w.2)) (t,x)))
  let trial : SoundState := B+∑ i ∈ Finset.Icc 1 N, (f⁻¹)^i • G i
  have graph : ‖trial-B‖ ≤ Y*f⁻¹ := (P.closedPhaseGraph_stateDistances hN ray.time_pos hf zero_le_one
    (fun s => ⟨mul_pos leading.1 (hg s).1,((hg s).2.trans peak)⟩) (t,x) ⟨t.property,mem_univ _⟩).1.trans
      (mul_le_mul_of_nonneg_right finiteCost (inv_nonneg.mpr (zero_le_one.trans hf)))
  have corrected : ‖A-trial‖ ≤ f⁻¹ := by
    have h := (correction.pointwise_state_distance (by norm_num) t x).trans error
    rw [same] at h
    exact h
  have dist : ‖A-B‖ ≤ μ^2 := (norm_sub_le_norm_sub_add_norm_sub A trial B).trans ((add_le_add corrected graph).trans
    ((add_comm _ _).le.trans pay))
  exact norm_prod_le_iff.mp dist

end ChaplyginBlowup.Seed
