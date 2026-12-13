import ChaplyginBlowup.FirstPacketPhysicalNewtonGraphsAtMach
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCaps
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! Closed phase and residual bounds for the selected finite packet at the
actual first frequency. All three bounds use the original phase and profile sum. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_closed_phase_residual_caps_at_mach
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Cprofile : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) :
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
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      ∀ {Rseed R U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ Rseed → Rseed ≤ R → T ≤ Tseed → ray.data.Θ ≤ 4*Xscale^2 →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        let I := Icc (0:ℝ) T
        let slab := I ×ˢ (univ : Set Space)
        let X (w : SpaceTime) := ray.maps w.1 w.2
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
        ∀ {amp : I → ℝ} {leading : SoundProfile}
          (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Q := normalizedProfileRemainderWithin slab N freq⁻¹ old φ V
          ∃ B Cmass Cmom : ℝ,
            0 ≤ B ∧ 0 ≤ Cmass ∧ 0 ≤ Cmom ∧ B ≤ Yquarter ∧ Cmass ≤ Yquarter ∧ Cmom ≤ Yquarter ∧
            (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) ∧
            (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) ∧
            ∀ (t : I) (y : Space × ℝ),
              ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom := by
  have derivativeClass := exists_first_ray_same_prefix_newton_derivative_class
  rcases derivativeClass with ⟨Cder,hCder,join⟩
  obtain ⟨Ed,hEd,derivativePay⟩ := exists_first_packet_newton_derivative_cost_at_scale
    (Cprofile := Cprofile) hRm hL hCf hCw (zero_le_one.trans hCder)
  obtain ⟨Ep,hEp,primitive⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf hCw le_rfl le_rfl le_rfl
  let E := max Ed Ep
  let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
  let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
  let Ccost := 67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖
  have costOne : 1 ≤ Ccost := by
    dsimp only [Ccost]
    linarith only [Nat.cast_nonneg (α := ℝ) N,norm_nonneg Ls,norm_nonneg Lv]
  have hD := mul_pos hRm (zero_lt_one.trans_le hL)
  filter_upwards [eventually_first_packet_newton_graph_frequency_gates (Dgraph := 4*Ccost) (E := E)
      hD (mul_nonneg (by norm_num) (zero_le_one.trans costOne)),
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)).eventually
      (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one))] with μ gate hX hμ hμ₁
  intro Xscale z S T Tseed Gparent K ℓ freq Yquarter Rseed R U bParent u ray
    hRseed hRadius hWindow hTheta hChild state I slab X Y normal φ old amp leading P cost hU hAmp V Q
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  let Peak := 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀
  have hPeak : 0 ≤ Peak := (hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp _).2
  have primitivePrices := primitive hμ hμ₁ ray hX hWindow hTheta hChild
  have hK : 1 ≤ K := Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans primitivePrices.1))
  have peakPrice : Peak ≤ Real.exp (E*z) := primitivePrices.2.2.2.2.2.2.2.2.2.1.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hz)))
  have hOld : ContDiffOn ℝ ∞ old slab :=
    state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl)
  have arrays := join ray hK hRseed hRadius hWindow state.parent.solves state.weighted hOld P cost
  rcases arrays with ⟨paidOne,P',sameMean,sameOsc,_sameMeanCap,_sameOscCap,paidCost,
    H,hH,hHPaid,oldWords,normalWords,normalJets,_timeJets,parentWords⟩
  have paid : max U (1+Cder*(1+Real.log (1+T)+Real.log K+Cw*Gparent)) ≤ E*z := by
    have atEd := derivativePay hμ hμ₁ ray.time_pos.le hX hWindow hU
    exact (show max U (1+Cder*(1+Real.log (1+T)+Real.log K+Cw*Gparent)) ≤ Ed*z by
      simpa only [K,Real.log_exp] using atEd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hz))
  have hTotal : 1 ≤ E*z := paidOne.trans paid
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hHcap : H ≤ Real.exp (E*z) := hHPaid.trans (Real.exp_le_exp.mpr paid)
  have phaseData := ray.closed_material_phase n₀
  rcases phaseData with ⟨hφ,hNormal,_phaseAlong,hCov,_covAlong,_material,_nonzero⟩
  have hGrad : EqOn normal (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := by
    intro w hw
    have sub : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ slab := prod_mono Ioo_subset_Icc_self Subset.rfl
    have near := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) sub
    have gradient : HasGradientAt (fun y => φ (w.1,y)) (normal w) w.2 :=
      hasGradientAt_iff_hasFDerivAt.mpr (hCov ⟨w.1,(sub hw).1⟩ w.2)
    rw [spatialGradient_slice ((hφ.contDiffAt near).differentiableAt (by simp)),gradient.gradient]
  have closed := P'.closedPhaseGraph_newtonResidualCaps ray.time_pos hN gate.1 hPeak hAmp
    (fun _ => H) (fun _ => H) (fun _ => H) hOld hφ hNormal hGrad
    (soundJetResidualWithin_zero_of_exact_parent ray.time_pos hWindow state.parent.solves hOld)
    (fun _ _ => ⟨hH₀,hH₀⟩) (fun _ _ => hH₀) oldWords normalWords parentWords
  have capCosts := P'.newtonResidualCaps_le_exp_of_commonCost hTotal hPeak peakPrice
    (paidCost.mono paid paid) le_rfl (fun _ => H) (fun _ => H) (fun _ => H)
    (fun _ _ => ⟨⟨hH₀,hHcap⟩,hH₀,hHcap⟩) (fun _ _ => ⟨hH₀,hHcap⟩)
  have frequency : 4*Ccost*(E*z) ≤ Real.log freq := (gate.2.2.2 (E*z) le_rfl).1
  have priced := capCosts.2.2.2.2 gate.1 frequency
  have quarter : Real.exp (Real.log freq/4) = Yquarter := by
    change Real.exp (Real.log (Real.exp (z^(3/2:ℝ)))/4) = _
    rw [Real.log_exp]
  have phasePay : H ≤ Yquarter := hHcap.trans ((Real.exp_le_exp.mpr (by
    have lower := le_mul_of_one_le_left (zero_le_one.trans hTotal) costOne
    linarith only [frequency,lower])).trans_eq quarter)
  refine ⟨H,_,_,hH₀,closed.1,closed.2.1,phasePay,priced.2.2.1.trans_eq quarter,
    priced.2.2.2.trans_eq quarter,preparedPacket_phaseDerivative_le_of_totalJets hCov normalJets,?_,?_⟩
  · simpa only [sameMean,sameOsc] using closed.2.2.1
  · simpa only [sameMean,sameOsc] using closed.2.2.2

end ChaplyginBlowup.Seed
