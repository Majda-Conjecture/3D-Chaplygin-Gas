import ChaplyginBlowup.FirstPacketClosedVelocityAtMach
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! Strict state reserves for the actual first finite phase sum. Both
time endpoints belong to the same original seed window. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

theorem SeedMachStateBound.closed_newton_parent_state_margin
    {T Tseed μ Kstate : ℝ} {u : Flow}
    (state : SeedMachStateBound Tseed μ Kstate u) (hWindow : T ≤ Tseed)
    (hK : 0 ≤ Kstate) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hSmall : Kstate*μ ≤ 1/8) :
    ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      (1/2:ℝ)+2*(1/16) ≤ (u.ρ w.1 w.2)⁻¹ ∧ (u.ρ w.1 w.2)⁻¹ ≤ 2-2*(1/16) ∧
      ‖u.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*(u.ρ w.1 w.2)⁻¹ := by
  intro w hw
  have actual := state ⟨w.1,⟨hw.1.1,hw.1.2.trans hWindow⟩⟩ w.2
  have sound : |(u.ρ w.1 w.2)⁻¹-1| ≤ 1/8 := by
    have small : Kstate*μ^2 ≤ 1/8 := calc
      _ = (Kstate*μ)*μ := by ring
      _ ≤ Kstate*μ := mul_le_of_le_one_right (mul_nonneg hK hμ) hμ₁
      _ ≤ _ := hSmall
    simpa only [Real.norm_eq_abs] using actual.2.trans small
  exact ⟨by linarith only [(abs_le.mp sound).1],by linarith only [(abs_le.mp sound).2],
    by linarith only [actual.1.trans hSmall,(abs_le.mp sound).1]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_closed_state_margins_at_mach
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Cprofile Kstate : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hKstate : 0 ≤ Kstate) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let Xscale := μ^(-1/(Rm*L))
      let z := Xscale^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Tseed := 6*Xscale^(-(498:ℝ))/μ
      let Gparent := 1+(1+Rm)*Real.log (Xscale^L)
      let K := Real.exp (Cf*Gparent)
      let ℓ := Real.exp (-8*z)
      let freq := outerLayerFrequency z 0
      ∀ {u : Flow} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        T ≤ Tseed → ray.data.Θ ≤ 4*Xscale^2 → ray.data.hchild = outerShearSize z 1 →
        SeedMachStateBound Tseed μ Kstate u →
        let X (w : SpaceTime) := ray.maps w.1 w.2
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
        ∀ {R U : ℝ} {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space},
          ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
            (1/2:ℝ)+1/16 ≤ (Z w).snd ∧ (Z w).snd ≤ 2-1/16 ∧
            ‖(Z w).fst‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*(Z w).snd := by
  obtain ⟨Epeak,_hEpeak,peak⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf hCw le_rfl le_rfl le_rfl
  let Etotal := max 1 (max Cprofile Epeak)
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, Kstate*μ < 1/8 :=
    (show Tendsto (fun μ : ℝ => Kstate*μ) (𝓝[>] 0) (𝓝 0) from by
      simpa only [mul_zero] using
        (show Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).const_mul Kstate).eventually_lt_const (by norm_num)
  have hD : 0 < Rm*L := mul_pos hRm (zero_lt_one.trans_le hL)
  filter_upwards [eventually_first_packet_newton_graph_frequency_gates
    (Dgraph := 4*(20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖))
    (E := Etotal) hD (by positivity),
    eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hD
      (by norm_num : (0:ℝ) < 1/16) 0,
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)).eventually
      (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)),small]
      with μ gate quarter hX hμ hμ₁ hSmall
  intro Xscale z S T Tseed Gparent K ℓ freq u ray hWindow hTheta hChild state
    X Y normal φ old R U amp a P cost hU hAmp V Z
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  have payCost : U ≤ Etotal*z := hU.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans hz))
  have payPeak : 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀ ≤ Real.exp (Etotal*z) :=
    ((peak hμ hμ₁ ray hX hWindow hTheta hChild).2.2.2.2.2.2.2.2.2.1).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hz)))
  have payMargin : ((1:ℝ)/16)⁻¹ ≤ Real.exp (Real.log freq/4) := by
    have h := (div_le_iff₀ (Real.exp_pos _)).mp (quarter 0).2.2.2.2.1
    change (8:ℝ) ≤ (1/16)*Real.exp (z^(3/2:ℝ)/4) at h
    have cap : (16:ℝ) ≤ Real.exp (z^(3/2:ℝ)/4) := by linarith only [h]
    simpa only [one_div,inv_inv,freq,outerLayerFrequency,outerFastScale,Real.log_exp] using cap
  have margins := P.closedPhaseGraph_stateMargins_of_commonCost (d := 1/2) (D := 2)
    (ν := 1/2) (e := 1/16) hN ray.time_pos gate.1
    ((hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp (leftEndpoint ray.time_pos.le)).2)
    hAmp (by norm_num) (by norm_num) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hz)
    payPeak (cost.mono payCost payCost) le_rfl (gate.2.2.2 (Etotal*z) le_rfl).1 payMargin
    (state.closed_newton_parent_state_margin hWindow hKstate (show 0 < μ from hμ).le hμ₁ hSmall.le)
  exact fun w hw => ⟨(margins w hw).1,(margins w hw).2.1,(margins w hw).2.2.1⟩

end ChaplyginBlowup.Seed
