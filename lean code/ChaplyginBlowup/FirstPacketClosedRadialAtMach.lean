import ChaplyginBlowup.FirstPacketRadialMarginFromActualParent
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketNewtonGraphFrequency

/-! Pay the completed first packet's radial error threshold using its
actual Mach frequency. The remaining inputs are the retained original
parent, leading geometry and same physical candidate. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_closed_radial_at_mach
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Cprofile Eslow Cradius ε : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw)
    (hSlow : 0 ≤ Eslow) (hRadiusCost : 0 ≤ Cradius) (hε : 0 < ε) :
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
      ∀ {Rseed R U δ : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
        (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
          (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v)),
        1 ≤ Rseed → Rseed ≤ R → T ≤ Tseed → ray.data.Θ ≤ 4*Xscale^2 →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) u → 7*δ ≤ ε/2 →
        (∀ (t : Icc (0:ℝ) T) x,
          3/4 ≤ coeff.C (t,x) ∧ coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x)) →
        FirstOuterRayLeadingRadialReserve ray (fun w => (u.ρ w.1 w.2)⁻¹) ε →
        R ≤ Real.exp (Cradius*z) →
        let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        let X (w : SpaceTime) := ray.maps w.1 w.2
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
        ∀ {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a Vleading →
          (∀ w ∈ slab, ‖fderivWithin ℝ a slab w‖ ≤ Real.exp (Eslow*z)) →
          ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          ∀ (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space), ContDiff ℝ 2 c₁ → ContDiff ℝ 2 v₁ →
          EqOn (fun w => (v₁ w,c₁ w)) Z slab →
          (∀ w ∈ slab, (1:ℝ)/2 ≤ c₁ w ∧ c₁ w ≤ 2 ∧ ‖v₁ w‖ ≤ (1/2)*c₁ w) →
          ∃ D : ℝ → ℝ, Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
            IntegrableOn D (Ioi 0) ∧
            (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
            eLpNorm D 1 (volume.restrict (Ioi 0))+
              (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4) := by
  obtain ⟨Cder,C₀,hCder,hC₀,construct⟩ := exists_first_packet_radial_margin_from_actual_parent
  obtain ⟨Ed,hEd,derivativePay⟩ := exists_first_packet_newton_derivative_cost_at_scale
    (Cprofile := Cprofile) hRm hL hCf hCw (zero_le_one.trans hCder)
  obtain ⟨Ep,hEp,primitive⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf hCw le_rfl le_rfl le_rfl
  let Etotal := Ed+Ep+Eslow+Cradius+ε⁻¹+Angle.period+8
  have prices : Ed ≤ Etotal ∧ Ep+2 ≤ Etotal ∧ Eslow ≤ Etotal ∧ Cradius ≤ Etotal ∧
      4 ≤ Etotal ∧ Angle.period ≤ Etotal ∧ ε⁻¹ ≤ Etotal := by
    dsimp only [Etotal]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hEd,hEp,hSlow,hRadiusCost,inv_pos.mpr hε,Angle.period_pos]
  filter_upwards [eventually_first_packet_newton_graph_frequency_gates
    (Dgraph := 14*preparedPacketRadialCostMultiplier C₀ N) (E := Etotal)
    (mul_pos hRm (zero_lt_one.trans_le hL))
      (by dsimp only [preparedPacketRadialCostMultiplier]; positivity),
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
      (mul_pos hRm (zero_lt_one.trans_le hL)))).eventually (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one))]
      with μ gate hX hμ hμ₁
  intro Xscale z S T Tseed Gparent K ℓ freq Rseed R U δ bParent u ray coeff
    hRseed hRadius hWindow hTheta hChild state radial hδ range reserve radius
    slab X Y normal φ old amp a Vleading leading slow P cost hU hAmp V Z c₁ v₁ hc₁ hv₁ agree range₁
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  obtain ⟨hGparent,_hEpz,_Gprice,Kprice,_Bprice,_Pprice,_derivative,_packet,_time,peakPrice,_gram⟩ :=
    primitive hμ hμ₁ ray hX hWindow hTheta hChild
  have lift {c : ℝ} (hc : c ≤ Etotal) : Real.exp (c*z) ≤ Real.exp (Etotal*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hz))
  have fixed {c : ℝ} (hc : c ≤ Etotal) : c ≤ Real.exp (Etotal*z) :=
    hc.trans ((le_mul_of_one_le_right (zero_le_one.trans (hEd.trans prices.1)) hz).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  have common : max U (1+Cder*(1+Real.log (1+T)+Real.log K+Cw*Gparent)) ≤ Etotal*z := by
    have paid := derivativePay hμ hμ₁ ray.time_pos.le hX hWindow hU
    simpa only [K,Real.log_exp] using paid.trans
      (mul_le_mul_of_nonneg_right prices.1 (zero_le_one.trans hz))
  have phasePrice : 2*K ≤ Real.exp (Etotal*z) := by
    have two : (2:ℝ) ≤ Real.exp (2*z) :=
      (show (2:ℝ) ≤ 2*z by linarith only [hz]).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ Real.exp (2*z)*Real.exp (Ep*z) := mul_le_mul two (Real.exp_le_exp.mpr Kprice)
        (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((Ep+2)*z) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := lift prices.2.1
  exact construct ray coeff hμ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hz]))
    (Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans hGparent))) hRseed hRadius hWindow
    state.parent.solves state.weighted radial range hε hδ reserve leading P cost common hAmp
    (fixed prices.2.2.2.2.1) (fixed prices.2.2.2.2.2.1) (fixed prices.2.2.2.2.2.2)
    (radius.trans (lift prices.2.2.2.1))
    (peakPrice.trans (lift ((le_add_of_nonneg_right zero_le_two).trans prices.2.1)))
    phasePrice (Real.exp_nonneg _) (lift prices.2.2.1) slow hN gate.1
    (gate.2.2.2 (Etotal*z) le_rfl).1 c₁ v₁ hc₁ hv₁ agree range₁

end ChaplyginBlowup.Seed
