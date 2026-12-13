import ChaplyginBlowup.FirstPacketClosedVelocityFromSeed
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketNewtonGraphFrequency
import ChaplyginBlowup.OuterMachQuarterFrequency

/-! Pay the retained first-ray velocity estimate at the actual first
packet frequency, with its actual activation peak and original profiles. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_closed_velocity_at_mach
    (N : ℕ) (hN : 2 ≤ N)
    {Rm L Cf Cw Cprofile Evelocity Bparent : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw)
    (hEvelocity : 1 ≤ Evelocity) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let Xscale := μ^(-1/(Rm*L))
      let z := Xscale^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Gparent := 1+(1+Rm)*Real.log (Xscale^L)
      let K := Real.exp (Cf*Gparent)
      let ℓ := Real.exp (-8*z)
      let Pparent := Real.exp (Bparent*Gparent)
      let freq := outerLayerFrequency z 0
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      let P₀ := 4*max (Pparent^2) (Real.exp (Evelocity*z))
      ∀ {u : Flow} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        T ≤ 6*Xscale^(-(498:ℝ))/μ → ray.data.Θ ≤ 4*Xscale^2 →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterRayClosedVelocityBudget ray (fun w => (u.ρ w.1 w.2)⁻¹) Pparent Evelocity z →
        let X (w : SpaceTime) := ray.maps w.1 w.2
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
        ∀ {R U : ℝ} {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a Vleading →
          ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) (Icc (0:ℝ) T ×ˢ univ) →
          2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Yquarter ∧
            ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖v w‖+1 ≤ P₀ ∧ ‖velocityJacobian v w‖+1 ≤ P₀ := by
  obtain ⟨Epeak,_hEpeak,peak⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf hCw le_rfl le_rfl le_rfl
  let Etotal := max (1+Angle.period) (max Cprofile (max Epeak Evelocity))
  have prices : Cprofile ≤ Etotal ∧ Epeak ≤ Etotal ∧ Evelocity ≤ Etotal ∧ Angle.period ≤ Etotal :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _)⟩
  have hD : 0 < Rm*L := mul_pos hRm (zero_lt_one.trans_le hL)
  filter_upwards [eventually_first_packet_newton_graph_frequency_gates
    (Dgraph := 11*(20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖))
    (E := Etotal) hD (by positivity),
    eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hD zero_lt_one (276*(2*Evelocity+2)),
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)).eventually
      (eventually_ge_atTop (7:ℝ)),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (show ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 from
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one))]
      with μ gate quarter hX hμ hμ₁
  intro Xscale z S T Gparent K ℓ Pparent freq Yquarter P₀ u ray hWindow hTheta hChild velocity
    X Y normal φ old R U amp a Vleading leading P cost hU hAmp V Z v hv hAgree
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  have payCost : U ≤ Etotal*z :=
    hU.trans (mul_le_mul_of_nonneg_right prices.1 (zero_le_one.trans hz))
  have payPeak : 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀ ≤ Real.exp (Etotal*z) :=
    ((peak hμ hμ₁ ray hX hWindow hTheta hChild).2.2.2.2.2.2.2.2.2.1).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right prices.2.1 (zero_le_one.trans hz)))
  have payPeriod : Angle.period ≤ Real.exp (Etotal*z) :=
    prices.2.2.2.trans ((le_mul_of_one_le_right
      (zero_le_one.trans (hEvelocity.trans prices.2.2.1)) hz).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  have payFrequency : 11*((20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*(Etotal*z)) ≤
      Real.log freq := by
    simpa only [mul_assoc] using (gate.2.2.2 (Etotal*z) le_rfl).1
  exact velocity leading P hN gate.1
    ((hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp (leftEndpoint ray.time_pos.le)).2)
    hAmp (one_le_mul_of_one_le_of_one_le (hEvelocity.trans prices.2.2.1) hz) payPeak
    (cost.mono payCost payCost) le_rfl
    (mul_le_mul_of_nonneg_right prices.2.2.1 (zero_le_one.trans hz)) payPeriod
    (quarter 0).2.2.2.2.2 payFrequency v hv hAgree

end ChaplyginBlowup.Seed
