import ChaplyginBlowup.FirstPacketTrialFromRadialPhysicalGraph
import ChaplyginBlowup.FirstPacketPreparedNewtonRadialAtCost

/-! The remaining spatial enthalpy Hessian estimate and the Newton base
on the same original finite profile, phase, graph and correction radius. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray Sobolev TimeSobolev Newton EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The spatial part of Lu's first-packet curvature input. The parent
quadratic form and the two finite-frequency tail powers remain explicit. -/
def FirstPacketSpatialHessianBounds (T μ X z C η : ℝ) (U : SpaceTime → SoundState) : Prop :=
  let freq := outerLayerFrequency z 0
  let Y := Real.exp (z^(3/2:ℝ)/4)
  ∃ lead tail soundCap : ℝ,
      0 ≤ lead ∧ lead*T^2/Real.pi^2 ≤ η/2 ∧ 0 ≤ tail ∧ tail ≤ Y ∧
      0 ≤ soundCap ∧ soundCap ≤ Y ∧
      ∀ (t : Icc (0:ℝ) T) x,
        let c (y : Space) := (U (t,y)).snd
        let H := fderiv ℝ (gradient (fun y : Space => (1-(c y)^2)/2)) x
        |c x| ≤ soundCap ∧ ‖gradient c x‖ ≤ soundCap ∧ ‖fderiv ℝ (gradient c) x‖ ≤ soundCap ∧
        ‖H‖ ≤ (C+2*C*(64*Real.exp 6+1)+2)*(μ^2*X^1000*Real.exp z) ∧
        ∀ e : Space, ⟪H e,e⟫_ℝ ≤ (C*μ^2+lead+tail*(freq⁻¹+(freq^2)⁻¹))*‖e‖^2

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- Weighted trace of the physical base, its two Carleman estimates and
the complete low geometry for every admissible trial about that base. -/
def FirstPacketPhysicalTrialAtRadius {T freq R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R)
    (bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (U : SpaceTime → SoundState)
    (Cinv κ₀ Qmax ε C Bphys γ : ℝ) : Prop :=
  let G := 1+Real.log freq
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  let p := zero_lt_one.trans_le hf
  let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
  let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
  let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let Aop := weightedSoundRestLinear hT.le p b (5/4) (zero_lt_one.trans_le hR)
  let Bop := weightedSoundBilinear hT.le p (by norm_num : 0 ≤ (5:ℝ)/4)
    (zero_lt_one.trans_le hR) b ((by decide : 2 ≤ 6).trans hb)
  ∃ base : ScaledSoundCorrectionSpace hT.le p b,
    (∀ t : Icc (0:ℝ) T, (trace base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
    carlemanOrderNorm G freq lower base ≠ ⊤ ∧
    carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
      carlemanOrderNorm G freq readout (angularFourierFactor • (Aop base+Bop base base)) ≤
        ENNReal.ofReal (Real.exp (2*G)) ∧
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G
      (5/4) R γ bLin b base

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The selected ray and finite prefix, together with the radial, flow and
closed phase estimates for their actual finite sum. -/
def FirstOuterRayPreparedNewtonData
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N b : ℕ) (hb : 6 ≤ b) (R U freq : ℝ) (hf : 1 ≤ freq)
    (Pparent P₀ Yquarter ε : ℝ) (atBase : (SpaceTime → SoundState) → Prop) : Prop :=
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
       atBase Z) ∧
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
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- Extend the radial result for the original selected P. Its spatial
Hessian bounds give a trial at the common radius for that same finite sum. -/
def FirstOuterRayPreparedNewtonTrialFromHessian
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N b : ℕ) (hb : 6 ≤ b) (R U freq : ℝ) (hf : 1 ≤ freq)
    (Pparent P₀ Yquarter ε : ℝ)
    (Xscale z Ch η Cinv κ₀ Qmax C Rcorr Bphys γ : ℝ) (hRcorr : 1 ≤ Rcorr) (bLin : ℕ) : Prop :=
  FirstOuterRayPreparedNewtonData (u := u) ray hμ N b hb R U freq hf Pparent P₀ Yquarter ε
    (fun Z => FirstPacketSpatialHessianBounds (S/μ) μ Xscale z Ch η Z →
      FirstPacketPhysicalTrialAtRadius ray.time_pos hf hRcorr bLin b hb N Z Cinv κ₀ Qmax ε C Bphys γ)

end ChaplyginBlowup.Seed
