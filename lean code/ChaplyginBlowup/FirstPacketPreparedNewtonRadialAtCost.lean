import ChaplyginBlowup.FirstPacketPreparedNewtonFlowAtCost
import ChaplyginBlowup.FirstPacketClosedRadialAtMach

/-! Retain the same selected physical Newton graph and flow while attaching
the radial estimate to every representative of that very finite sum. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The same completed prefix, physical graph and actual flow, with a
radial budget for every agreeing physical representative of its state. -/
def FirstOuterRayPreparedNewtonRadialAtCost
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N b : ℕ) (hb : 6 ≤ b) (R U freq : ℝ) (hf : 1 ≤ freq)
    (Pparent P₀ Yquarter ε : ℝ) : Prop :=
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
      (let Vsum (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
       let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • Vsum i (phaseGraph freq φ w)
       ∀ (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space), ContDiff ℝ 2 c₁ → ContDiff ℝ 2 v₁ →
       EqOn (fun w => (v₁ w,c₁ w)) Z (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
       ∃ D : ℝ → ℝ, Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
         IntegrableOn D (Ioi 0) ∧
         (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
         eLpNorm D 1 (volume.restrict (Ioi 0))+
           (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4)) ∧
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
theorem eventually_first_packet_prepared_newton_radial_at_cost
    (b : ℕ) (hb : 6 ≤ b) (N : ℕ) (hN : 2 ≤ N)
    {Rm L Cf Cw Cprofile Eslow Cradius ε : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L)
    (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hSlow : 0 ≤ Eslow)
    (hRadiusCost : 0 ≤ Cradius) (hε : 0 < ε) :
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
      ∀ {Rseed R U Pparent P₀ Yquarter δ : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
        (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
          (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v))
        (hμ : 0 < μ) (hf : 1 ≤ freq),
        1 ≤ Rseed → Rseed ≤ R → T ≤ Tseed →
        FirstOuterSeedState true T Tseed (Xscale^L) Rseed Gparent bParent u (Cw*Gparent) →
        ray.data.Θ ≤ 4*Xscale^2 → ray.data.hchild = outerShearSize z 1 →
        SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) u → 7*δ ≤ ε/2 →
        (∀ (t : Icc (0:ℝ) T) x,
          3/4 ≤ coeff.C (t,x) ∧ coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x)) →
        FirstOuterRayLeadingRadialReserve ray (fun w => (u.ρ w.1 w.2)⁻¹) ε →
        R ≤ Real.exp (Cradius*z) →
        (∀ {a : SpaceTime → Space} {V : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a V →
          ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
            ‖fderivWithin ℝ a (Icc (0:ℝ) T ×ˢ (univ : Set Space)) w‖ ≤ Real.exp (Eslow*z)) →
        U ≤ Cprofile*z →
        FirstOuterRayPreparedNewtonFlowAtCost ray hμ N b hb R U freq hf Pparent P₀ Yquarter →
        FirstOuterRayPreparedNewtonRadialAtCost ray hμ N b hb R U freq hf Pparent P₀ Yquarter ε := by
  filter_upwards [eventually_first_packet_closed_radial_at_mach N hN
    (Cprofile := Cprofile) hRm hL hCf hCw hSlow hRadiusCost hε] with μ radial
  intro Xscale z Tseed S T Gparent K ℓ freq Rseed R U Pparent P₀ Yquarter δ bParent u ray coeff hμ hf
    hRseed hRadius hWindow state hTheta hChild parentRadial hδ range reserve radius slow hU flow
  rcases flow with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,bounds,physical,phase⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,bounds,physical,?_,phase⟩
  intro Vsum Zsum c₁ v₁ hc₁ hv₁ agree
  have actualRange : ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      (1:ℝ)/2 ≤ c₁ w ∧ c₁ w ≤ 2 ∧ ‖v₁ w‖ ≤ (1/2)*c₁ w := by
    intro w hw
    have h : (1/2:ℝ)+1/16 ≤ (Zsum w).snd ∧ (Zsum w).snd ≤ 2-1/16 ∧
        ‖(Zsum w).fst‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*(Zsum w).snd := bounds.1 w hw
    rw [← agree hw] at h
    exact ⟨by linarith only [h.1],by linarith only [h.2.1],by linarith only [h.2.2]⟩
  exact radial ray coeff hRseed hRadius hWindow hTheta hChild state parentRadial hδ range reserve radius
    leading (slow leading) P cost hU (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩)
    c₁ v₁ hc₁ hv₁ agree actualRange

end ChaplyginBlowup.Seed
