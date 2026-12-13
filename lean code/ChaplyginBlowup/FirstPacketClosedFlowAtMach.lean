import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketParentFlowLipschitz
import ChaplyginBlowup.FirstPacketPhysicalNewtonGraphsAtMach
import ChaplyginBlowup.OuterSeedFirstPacketTimeGrades
import ChaplyginBlowup.SoundProfileClosedFlowCommonCost

/-! Construct the completed first packet's actual flow at the original
Mach schedule. The finite prefix cost is paid by the frequency before
the physical flow exponent is read; that exponent is independent of N. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff NNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_closed_flow_at_mach
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Cprofile Bjet : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hBjet : 0 ≤ Bjet) :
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
      let G := 1+Real.log freq
      ∀ {Rseed R U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ Rseed → T ≤ Tseed → ray.data.Θ ≤ 4*Xscale^2 →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        let X (w : SpaceTime) := ray.maps w.1 w.2
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
        ∀ {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a Vleading →
          ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          ∀ (v : SpaceTime → Space), ContDiff ℝ 2 v → ClosedBackgroundSobolevPath ray.time_pos v 0 →
          EqOn v (Prod.fst ∘ Z) (Icc (0:ℝ) T ×ˢ univ) →
          ∀ M Ljet H : ℝ≥0,
          (∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ Ljet) →
          (∀ t ∈ Icc (0:ℝ) T, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
          (H:ℝ) ≤ Real.exp (Bjet*G) →
          ∃ F : ℝ≥0, (1:ℝ) ≤ F ∧ (F:ℝ) ≤ Real.exp ((Bjet+5)*G) ∧
            T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((Bjet+5)*G) ∧
            Nonempty (PreparedPacketClosedFlow T v F (T*(H:ℝ)*(F:ℝ)^4)) := by
  obtain ⟨Cder,hCder,parentFlow⟩ := exists_first_ray_parent_flow_lipschitz_cost
  obtain ⟨E,hE,primitive⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := Cder) (Bparent := 0) hRm hL hCf hCw le_rfl (zero_le_one.trans hCder) le_rfl
  let Etotal := max E Cprofile
  filter_upwards [eventually_first_packet_newton_graph_frequency_gates
    (Dgraph := 11*(20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖))
    (E := Etotal) (mul_pos hRm (zero_lt_one.trans_le hL)) (by positivity),
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
      (mul_pos hRm (zero_lt_one.trans_le hL)))).eventually (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one))]
      with μ gate hX hμ hμ₁
  intro Xscale z S T Tseed Gparent K ℓ freq G Rseed R U bParent u ray hRseed hWindow
    hTheta hChild state X Y normal φ old amp a Vleading leading P cost hU hAmp V Z v hv Pv hAgree
    M Ljet H hVelocity hJacobian hH
  obtain ⟨hGparent,hEz,_Gpay,_Kpay,_Bpay,_Ppay,derCost,_packet,payTime,payPeak,_gram⟩ :=
    primitive hμ hμ₁ ray hX hWindow hTheta hChild
  have prices : E*z ≤ Etotal*z ∧ U ≤ Etotal*z := by
    have hz : 0 ≤ z := (zero_le_one.trans (Real.one_le_rpow
      ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num : (0:ℝ) ≤ 1/4)))
    exact ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) hz,
      hU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)⟩
  obtain ⟨hLip,hInv,hInvLip⟩ := parentFlow ray
    (Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans hGparent)))
    (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num : (5:ℝ)/4 ≤ 3/2) hRseed
    state.weighted (state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl))
    (Etotal*z) (by simpa only [K,Real.log_exp] using derCost.trans prices.1)
  have transverse : ∀ (t : Icc (0:ℝ) T) x, ⟪normal (t,x),a (t,x)⟫_ℝ = 0 := by
    have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hz : 0 ≤ z := zero_le_one.trans (Real.one_le_rpow
        ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num : (0:ℝ) ≤ 1/4))
      linarith only [hz])
    exact fun t x => (ray.leading_amplitude_material_equation hμ (Real.exp_pos _) hℓ₁
      (Real.exp_pos _).le leading (t,x) ⟨t.property,mem_univ _⟩).1
  obtain ⟨_phase,_normal,label,phaseDerivative,_rest⟩ := ray.closed_material_phase n₀
  have actual := P.exists_closedRepresentative_packetFlow_of_commonCost ray.maps (innerSL ℝ n₀)
    ((innerSL_apply_norm ℝ n₀).trans_le (by
      rw [first_outer_phase_normal_eq_axis_two]
      simp only [axis,PiLp.norm_single,norm_one,le_refl]))
    ray.time_pos hN gate.1
    ((hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp (leftEndpoint ray.time_pos.le)).2)
    hAmp (hEz.trans prices.1) (payPeak.trans (Real.exp_le_exp.mpr prices.1))
    (cost.mono prices.2 prices.2) le_rfl hBjet
    (Real.toNNReal (Real.exp (Etotal*z))) (Real.toNNReal (Real.exp (Etotal*z))) M Ljet H
    (payTime.trans (Real.exp_le_exp.mpr prices.1))
    (by rw [Real.coe_toNNReal _ (Real.exp_pos _).le])
    (by rw [Real.coe_toNNReal _ (Real.exp_pos _).le])
    (by simpa only [mul_assoc] using (gate.2.2.2 (Etotal*z) le_rfl).1) hH
    ray.smooth_velocity.continuousOn ray.regular ray.initial
    (fun t ht => (ray.smooth_forward.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht,mem_univ x⟩)).differentiable (by simp))
    (fun t ht => label ⟨t,ht⟩) (fun t ht => phaseDerivative ⟨t,ht⟩)
    (fun t ht => transverse ⟨t,ht⟩) (fun t ht => hLip ⟨t,ht⟩)
    (fun t ht => hInv ⟨t,ht⟩) (fun t ht => hInvLip ⟨t,ht⟩)
    v hv Pv hAgree (fun t ht => hVelocity ⟨t,ht⟩) hJacobian
  exact ⟨_,actual.2.1,actual.2.2.1,actual.2.2.2.1,actual.2.2.2.2⟩

end ChaplyginBlowup.Seed
