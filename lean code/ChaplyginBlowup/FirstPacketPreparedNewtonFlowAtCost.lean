import ChaplyginBlowup.FirstPacketPreparedNewtonLowStateAtCost
import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphFlowData
import ChaplyginBlowup.FirstPacketClosedFlowAtMach

/-! Attach the actual flow to the same first prefix, physical graph,
state reserves and paid low velocity parameter. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The original completed prefix and its physical graphs, state and
velocity bounds, now with the graph velocity's actual prepared flow. -/
def FirstOuterRayPreparedNewtonFlowAtCost
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N b : ℕ) (hb : 6 ≤ b) (R U freq : ℝ) (hf : 1 ≤ freq)
    (Pparent P₀ Yquarter : ℝ) : Prop :=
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
      (let Vsum (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
       let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • Vsum i (phaseGraph freq φ w)
       (∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
         (1/2:ℝ)+1/16 ≤ (Z w).snd ∧ (Z w).snd ≤ 2-1/16 ∧
         ‖(Z w).fst‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*(Z w).snd) ∧
       ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) (Icc (0:ℝ) T ×ˢ univ) →
         2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Yquarter ∧
           ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖v w‖+1 ≤ P₀ ∧ ‖velocityJacobian v w‖+1 ≤ P₀) ∧
      (∀ {Rcorr : ℝ} (hRcorr : 1 ≤ Rcorr), R ≤ Rcorr →
        let Vsum (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
        let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • Vsum i (phaseGraph freq φ w)
        let Q := normalizedProfileRemainderWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) N freq⁻¹ old φ Vsum
        PreparedPacketPhysicalNewtonGraphFlowData (G := 1+Real.log freq) ray.time_pos hf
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
/-- The retained low-state bounds and the actual graph Hessian cap
supply all inputs of the new flow, without choosing another velocity. -/
theorem eventually_first_packet_prepared_newton_flow_at_cost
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
      ∀ {Rseed R U Pparent P₀ Yquarter : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
        (hμ : 0 < μ) (hf : 1 ≤ freq),
        1 ≤ Rseed → T ≤ Tseed →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        ray.data.Θ ≤ 4*Xscale^2 → ray.data.hchild = outerShearSize z 1 →
        U ≤ Cprofile*z →
        FirstOuterRayPreparedNewtonLowStateAtCost ray hμ N b hb R U freq hf Pparent P₀ Yquarter →
        FirstOuterRayPreparedNewtonFlowAtCost ray hμ N b hb R U freq hf Pparent P₀ Yquarter := by
  filter_upwards [eventually_first_packet_closed_flow_at_mach N hN
    (Cprofile := Cprofile) (Bjet := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant))
    hRm hL hCf hCw (by positivity [Real.log_nonneg (le_max_left (1:ℝ) preparedPacketClosedGraphDerivativeConstant)])]
      with μ flow
  intro Xscale z Tseed S T Gparent K ℓ freq Rseed R U Pparent P₀ Yquarter bParent u ray hμ hf
    hRseed hWindow state hTheta hChild hU low
  rcases low with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,bounds,physical,phase⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,bounds,?_,phase⟩
  intro Rcorr hRcorr hRadius Vsum Zsum Qsum
  rcases physical hRcorr hRadius with
    ⟨Lg,Ader,hLg,hLf,hAG,states,sources,v,c,traceState,traceSource,orderBound,compatible,
      baseBound,carleman,joint,hv,hc,agree,smooth,hcPath,hvPath,traceBase,hQ,residual,derivs,jac⟩
  refine ⟨Lg,Ader,hLg,hLf,hAG,states,sources,v,c,traceState,traceSource,orderBound,compatible,
    baseBound,carleman,joint,hv,hc,agree,smooth,hcPath,hvPath,traceBase,hQ,residual,derivs,jac,?_⟩
  have hAgreeV : EqOn v (Prod.fst ∘ Zsum) (Icc (0:ℝ) T ×ˢ univ) :=
    fun _ hw => congrArg Prod.fst (agree hw)
  have velocityBound : ∀ (t : Icc (0:ℝ) T) x,
      ‖v (t,x)‖ ≤ (Real.toNNReal P₀:ℝ) ∧ ‖velocityJacobian v (t,x)‖ ≤ (Real.toNNReal P₀:ℝ) := by
    have actual := bounds.2 v hv hAgreeV
    intro t x
    have h := actual.2.2.2.2 (t,x) ⟨t.property,mem_univ _⟩
    rw [Real.coe_toNNReal P₀ (zero_le_two.trans actual.1)]
    constructor <;> linarith only [h.1,h.2]
  have jetBound : (Real.toNNReal (preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖)):ℝ) ≤
      Real.exp ((7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant))*(1+Real.log freq)) := by
    rw [Real.coe_toNNReal (preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖))
      (mul_nonneg preparedPacketClosedGraphDerivativeConstant_pos.le
        (mul_nonneg (pow_nonneg (zero_le_one.trans hf) 6) (norm_nonneg (states 0))))]
    exact (le_max_right _ _).trans (preparedPacket_closedGraphDerivativeCap_le_exp hf
      (le_add_of_nonneg_right (Real.log_nonneg hf)) (le_add_of_nonneg_left zero_le_one) (baseBound.trans hLf))
  obtain ⟨Fflow,hFflow,flowPrice,secondPrice,actualFlow⟩ := flow ray hRseed hWindow hTheta hChild
    state leading P cost hU (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩)
    v hv (Classical.choice hvPath) hAgreeV (Real.toNNReal P₀) (Real.toNNReal P₀)
    (Real.toNNReal (preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖)))
    velocityBound jac jetBound
  exact ⟨Fflow,T*(Real.toNNReal (preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖)):ℝ)*(Fflow:ℝ)^4,
    hFflow,mul_nonneg (mul_nonneg ray.time_pos.le (NNReal.coe_nonneg _)) (pow_nonneg (NNReal.coe_nonneg Fflow) 4),
    by simpa only [show (7:ℝ)+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5 =
        12+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant) by ring] using flowPrice,
    by simpa only [show (7:ℝ)+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5 =
        12+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant) by ring] using secondPrice,
    actualFlow⟩

end ChaplyginBlowup.Seed
