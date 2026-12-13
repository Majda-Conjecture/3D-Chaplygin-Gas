import ChaplyginBlowup.FirstPacketPhysicalNewtonGraphsFromActualParent
import ChaplyginBlowup.FirstPacketNewtonGraphFrequency
import ChaplyginBlowup.OuterSeedFirstRayParentReflection

/-! At the manuscript Mach schedule, the actual completed first packet
constructs its physical Newton graphs without an assumed frequency gate. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_physicalNewtonGraphs_at_mach
    (b : ℕ) (hb : 6 ≤ b) (N : ℕ) (hN : 2 ≤ N)
    {Rm L Cf Cw Cprofile : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L)
    (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let Xscale := μ^(-1/(Rm*L))
      let z := Xscale^(1/4:ℝ)
      let Tseed := 6*Xscale^(-(498:ℝ))/μ
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Gparent := 1+(1+Rm)*Real.log (Xscale^L)
      let K := Real.exp (Cf*Gparent)
      let ℓ := Real.exp (-8*z)
      let freq := outerLayerFrequency z 0
      let G := 1+Real.log freq
      0 < μ ∧ μ ≤ 1 ∧ 7 ≤ Xscale ∧ ∃ hf : 1 ≤ freq,
      ∀ {Rseed R U Peak : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ Rseed → Rseed ≤ R → T ≤ Tseed →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        let X (q : SpaceTime) := ray.maps q.1 q.2
        let Y (q : SpaceTime) := (ray.maps q.1).symm q.2
        let normal (q : SpaceTime) := (velocityJacobian Y q).adjoint n₀
        let φ (q : SpaceTime) := innerSL ℝ n₀ (Y q)
        let old (q : SpaceTime) : SoundState := (u.v q.1 q.2,(u.ρ q.1 q.2)⁻¹)
        ∀ {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
          (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ Peak) → Peak ≤ Real.exp U →
          ∀ {Rcorr : ℝ} (hRcorr : 1 ≤ Rcorr), R ≤ Rcorr →
          let V (i : ℕ) (q : SpaceTime × ℝ) := P.mean i q.1+P.oscillation i q
          let Z (q : SpaceTime) := old q+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ q)
          let Q := normalizedProfileRemainderWithin slab N freq⁻¹ old φ V
          PreparedPacketPhysicalNewtonGraphData (G := G) ray.time_pos hf (by norm_num : 0 ≤ (5:ℝ)/4)
            hRcorr b hb N φ Z Q := by
  obtain ⟨Cder,Cgraph,hCder,hCgraph,construct⟩ :=
    exists_first_packet_physicalNewtonGraphs_from_actual_parent b hb
  obtain ⟨E,_hE,pay⟩ := exists_first_packet_newton_derivative_cost_at_scale
    (Cprofile := Cprofile) hRm hL hCf hCw (zero_le_one.trans hCder)
  let Dgraph := Cgraph*(1025+3*((N:ℝ)+1)+‖(toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap‖)
  have gates := eventually_first_packet_newton_graph_frequency_gates (Dgraph := Dgraph) (E := E)
    (mul_pos hRm (zero_lt_one.trans_le hL)) (by dsimp only [Dgraph]; positivity)
  filter_upwards [gates,
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
      (mul_pos hRm (zero_lt_one.trans_le hL)))).eventually (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one))]
      with μ gate hX hμ hμ₁
  intro Xscale z Tseed S T Gparent K ℓ freq G
  refine ⟨hμ,hμ₁,hX,gate.1,?_⟩
  intro Rseed R U Peak bParent u ray hRseed hRadius hWindow state slab X Y normal φ old
    amp leading P hCost hU hAmp hPeak Rcorr hRcorr hRRcorr V Z Q
  have hGparent : 0 ≤ Gparent := zero_le_one.trans (le_add_of_nonneg_right
    (mul_nonneg (by linarith only [hRm]) (Real.log_nonneg (Real.one_le_rpow
      ((by norm_num : (1:ℝ) ≤ 7).trans hX) (zero_le_one.trans hL)))))
  have actualCost : max U (1+Cder*(1+Real.log (1+T)+Real.log K+Cw*Gparent)) ≤ E*z := by
    simpa only [K,Real.log_exp] using pay hμ hμ₁ ray.time_pos.le hX hWindow hU
  have paid := gate.2.2.2 _ actualCost
  exact construct ray (Real.one_le_exp (mul_nonneg hCf hGparent)) hRseed hRadius hWindow
    state.parent.solves state.weighted
    (state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl))
    hN P hCost hAmp hPeak gate.1 hRcorr hRRcorr gate.2.1 gate.2.2.1
    (by simpa only [Dgraph,mul_assoc] using paid.1) paid.2

end ChaplyginBlowup.Seed
