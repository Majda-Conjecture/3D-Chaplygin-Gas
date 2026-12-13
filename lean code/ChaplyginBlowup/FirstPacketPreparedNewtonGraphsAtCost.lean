import ChaplyginBlowup.FirstPacketSelectedSeedPreparedPhase
import ChaplyginBlowup.FirstPacketPhysicalNewtonGraphsAtMach
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale

/-! The actual activation peak and the original completed profile costs
pay the physical Newton graphs without changing the selected profiles. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The original finite profiles with their closed phase identities and
physical Newton graphs at one specified frequency, on the same parent/ray. -/
def FirstOuterRayPreparedNewtonGraphsAtCost
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N b : ℕ) (hb : 6 ≤ b) (R U freq : ℝ) (hf : 1 ≤ freq) : Prop :=
  let T := S/μ
  ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
    (hEnd : μ*T ≤ ray.data.time ray.data.H) (a : SpaceTime → Space) (V : ℕ → SoundProfile),
    let g := geometryActivationWeight geometry hμ.le hEnd
    let amp (t : Icc (0:ℝ) T) := ray.data.amplitude*g t
    FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a V ∧
    (∀ t, 0 < g t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) ∧
    g (leftEndpoint ray.time_pos.le) = 1 ∧
    let X₀ (w : SpaceTime) := ray.maps w.1 w.2
    let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
    let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
    let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
    let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
    let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ∃ P : ClosedSoundProfilePrefix T (5/4) R N N X₀ normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
      (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
        P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
          soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
      (∀ (t : Icc (0:ℝ) T) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian (Function.uncurry u.v) (t,x) (a (t,x))⟫_ℝ/
          ((u.ρ t x)⁻¹*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
      P.CommonCostBound U U ∧
      (∀ {Rcorr : ℝ} (hRcorr : 1 ≤ Rcorr), R ≤ Rcorr →
        let Vsum (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
        let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • Vsum i (phaseGraph freq φ w)
        let Q := normalizedProfileRemainderWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) N freq⁻¹ old φ Vsum
        PreparedPacketPhysicalNewtonGraphData (G := 1+Real.log freq) ray.time_pos hf
          (by norm_num : 0 ≤ (5:ℝ)/4) hRcorr b hb N φ Z Q) ∧
      ∀ {freq : ℝ}, freq ≠ 0 →
      let Vsum (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • Vsum i (phaseGraph freq φ w)
      let Q := normalizedProfileRemainderWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) N freq⁻¹ old φ Vsum
      let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      ContDiffOn ℝ ∞ old slab ∧ ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ normal slab ∧
      (∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (Vsum i) Ω ∧
        ∀ w ∈ slab, Function.Periodic (fun θ => Vsum i (w,θ)) (2*Real.pi)) ∧
      ContDiffOn ℝ ∞ Z slab ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ w ∈ slab, Function.Periodic (fun θ => Q (w,θ)) (2*Real.pi)) ∧
      EqOn (fun w => soundJetResidual (Z w) (fderivWithin ℝ Z slab w))
        (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) slab ∧
      (∀ w ∈ slab, Z (soundSpaceReflect w) = soundStateReflect (Z w)) ∧
      ∀ W : SpaceTime → SoundState, ContDiff ℝ 2 W → EqOn W Z slab →
        EqOn (soundResidual (fun w => (W w).fst) (fun w => (W w).snd))
          (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) slab

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_prepared_newton_graphs_at_cost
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
      ∃ hf : 1 ≤ freq,
      ∀ {Rseed R U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)) (hμ : 0 < μ),
        1 ≤ Rseed → Rseed ≤ R → T ≤ Tseed →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        ray.data.Θ ≤ 4*Xscale^2 → ray.data.hchild = outerShearSize z 1 →
        U ≤ Cprofile*z →
        FirstOuterRayPreparedPhaseSumAtCost ray hμ N R U →
        FirstOuterRayPreparedNewtonGraphsAtCost ray hμ N b hb R U freq hf := by
  obtain ⟨Epeak,_hEpeak,peak⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf hCw le_rfl le_rfl le_rfl
  filter_upwards [eventually_first_packet_physicalNewtonGraphs_at_mach b hb N hN
    (Cprofile := max Cprofile Epeak) hRm hL hCf hCw] with μ graphs
  intro Xscale z Tseed S T Gparent K ℓ freq
  rcases graphs with ⟨hμPos,hμ₁,hX,hf,construct⟩
  refine ⟨hf,?_⟩
  intro Rseed R U bParent u ray hμ hRseed hRadius hWindow state hTheta hChild hU phases
  have peakBound := (peak hμPos hμ₁ ray hX hWindow hTheta hChild).2.2.2.2.2.2.2.2.2.1
  have hz : 0 ≤ z := by dsimp only [z,Xscale]; positivity
  have payCost : U ≤ max Cprofile Epeak*z :=
    hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)
  have payPeak : 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀ ≤
      Real.exp (max Cprofile Epeak*z) :=
    peakBound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hz))
  rcases phases with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,phase⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,?_,phase⟩
  exact construct ray hRseed hRadius hWindow state P (cost.mono payCost payCost) le_rfl
    (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩) payPeak

end ChaplyginBlowup.Seed
