import ChaplyginBlowup.FirstPacketPreparedNewtonGraphsAtCost

/-! The actual selected seed's same first prefix has physical Newton
graphs, strict state reserves and the paid low velocity parameter. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The same actual finite prefix, physical graphs and strict state
reserves, with low velocity bounds for every agreeing C2 representative. -/
def FirstOuterRayPreparedNewtonLowStateAtCost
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

end ChaplyginBlowup.Seed
