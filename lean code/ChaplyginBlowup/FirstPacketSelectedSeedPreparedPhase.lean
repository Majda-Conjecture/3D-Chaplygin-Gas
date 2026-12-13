import ChaplyginBlowup.FirstPacketCompletedClosedPhaseSum

/-! The actual selected first-packet prefix carries its closed finite
phase sum and exact normalized residual on the same original parent. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Retain the original complete profiles and their budgets while reading
the finite phase sum and its exact residual on the closed physical slab. -/
def FirstOuterRayPreparedPhaseSumAtCost
    {μ S ℓ K : ℝ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hμ : 0 < μ) (N : ℕ) (R U : ℝ) : Prop :=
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem FirstOuterRayCompletedProfilesAtCost.with_closed_phase_sums
    {μ S ℓ K Tseed freqParent Rseed G B R U : ℝ} {b N : ℕ} {u : Flow}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)} {hμ : 0 < μ}
    (h : FirstOuterRayCompletedProfilesAtCost ray hμ N R U)
    (hWindow : S/μ ≤ Tseed) (hRseed : 0 < Rseed)
    (state : FirstOuterSeedState true (S/μ) Tseed freqParent Rseed G b u B) :
    FirstOuterRayPreparedPhaseSumAtCost ray hμ N R U := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,secondSound,cost,?_⟩
  intro freq hFreq
  exact ray.completed_prefix_closed_phase_sum hWindow hRseed state _ a P
    (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩) parity hFreq

set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_exact_seed_with_prepared_first_packet_phase_sums
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ Cinv Cmajor δparent C₀ C₁ Eslow L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      2 ≤ Cinv ∧ 1 ≤ Cmajor ∧ 0 < δparent ∧ δparent ≤ δ ∧
      δparent ≤ annularDensityThreshold*(3/4)/4 ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 1 ≤ Eslow ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ Bparent : ℝ,
        max (1+Kstate+Cweighted)
          (510+Cweighted+Cflow+C₀*(1+Cweighted)+Real.log (1+max Cinv massEstimateConstant)) ≤ Bparent →
        ∃ (E : ℝ) (Cprofile : ℕ → ℝ), 1 ≤ E ∧ (∀ N, 1 ≤ Cprofile N) ∧
        ∀ᶠ μ : ℝ in 𝓝[>] 0,
          let X : ℝ := μ^(-1/(Rm*L))
          let z : ℝ := X^(1/4:ℝ)
          let Tseed := 6*X^(-(498:ℝ))/μ
          let S := outerSlowWidth z 0+6*outerSlowWidth z 1
          let T : ℝ := S/μ
          let ℓ := Real.exp (-8*z)
          let Rw := μ⁻¹*X^(9034:ℕ)
          let G : ℝ := 1+(1+Rm)*Real.log (X^L)
          let K := Real.exp (Cflow*G)
          let Pparent := Real.exp (Bparent*G)
          let Rmean : ℝ := max Rw (Pparent^45)
          ∃ hμ : 0 < μ, μ ≤ 1 ∧ 12000 ≤ X ∧
          ∃ old : ExactOuterLayer μ z 0,
            old.IsManuscriptSeed ∧
            ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
            SeedMachStateBound Tseed μ Kstate old.flow ∧
            SeedMachEnthalpyHessianBound Tseed μ X Ch old.flow ∧
            SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δparent) old.flow ∧
            T < Tseed ∧ 1 ≤ Rw ∧ 1 ≤ G ∧
            FirstOuterSeedState true T Tseed (X^L) Rw G b old.flow (Cweighted*G) ∧
            ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => old.flow.v w.1 w.2),
              ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
              ray.data.Θ ≤ 4*X^(2:ℕ) ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧
              ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2 ∧
              ray.data.nextTilt*(outerFrameScale z 1)^(2:ℕ) ∈ Icc (1/2:ℝ) 2 ∧
              FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
              FirstOuterRayPacketCylinderWordClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
                Rw (Cprop*G) (C*(G+(8:ℝ)*z)) ∧
              FirstOuterRayLeadingRadialReserve ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) ε ∧
              (∀ {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
                FirstOuterPacketLeadingProfilesOn ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) N a V →
                ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
                  ‖fderivWithin ℝ a (Icc (0:ℝ) T ×ˢ (univ : Set Space)) w‖ ≤ Real.exp (Eslow*z)) ∧
              FirstOuterRayClosedVelocityBudget ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
                (Real.exp (Bparent*G)) E z ∧
              FirstOuterSeedParentInverseBudget bLin old.flow T G Cweighted Cflow Cinv C₁
                (Real.exp (Bparent*G)) ∧
              FirstOuterSeedClosedInverseBackground T μ X Ch old.flow ∧
              ∀ N : ℕ, 2 ≤ N →
                FirstOuterRayPreparedPhaseSumAtCost ray hμ N Rmean
                  (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z)) := by
  intro Rm
  obtain ⟨Cinv,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacketCost,selected⟩ :=
    exists_exact_seed_with_completed_first_packet basis hs hη hδ hε q bLin b hsq hLin hb hq
  refine ⟨Cinv,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacketCost,?_⟩
  intro Bparent hBparent
  obtain ⟨E,Cprofile,hE,hProfile,seed⟩ := selected Bparent hBparent
  refine ⟨E,Cprofile,hE,hProfile,?_⟩
  filter_upwards [seed] with μ entry
  intro X z Tseed S T ℓ Rw G K Pparent Rmean
  rcases entry with ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete⟩
  exact ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,fun N hN => (complete N hN).with_closed_phase_sums
      hWindow.le (zero_lt_one.trans_le hRw) hStateClass⟩

end ChaplyginBlowup.Seed
