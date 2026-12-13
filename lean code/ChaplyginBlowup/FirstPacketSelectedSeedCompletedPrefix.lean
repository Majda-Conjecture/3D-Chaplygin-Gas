import ChaplyginBlowup.FirstPacketSelectedSeedInverseBackground
import ChaplyginBlowup.FirstPacketCompletedPrefixAtScale

/-! One selected exact seed and ray carry all finite completed first-packet
prefixes. Every cost is fixed before Mach, with the original initial data. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- A complete first-packet prefix on the original parent and ray,
including the actual second sound and its common logarithmic budget. -/
def FirstOuterRayCompletedProfilesAtCost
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
      P.CommonCostBound U U

set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_exact_seed_with_completed_first_packet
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
                FirstOuterRayCompletedProfilesAtCost ray hμ N Rmean
                  (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z)) := by
  intro Rm
  obtain ⟨εcore,Ccore,Cmajor,hCore,hCcore,hMajor,profiles⟩ :=
    exists_first_packet_completed_prefix_at_scale basis bLin hLin
  let δseed := min δ (min εcore 1/21)
  have hδseed : 0 < δseed := lt_min hδ (div_pos (lt_min hCore zero_lt_one) (by norm_num))
  obtain ⟨C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hPacketCost,selected⟩ :=
    exists_exact_seed_with_closed_parent_inverse_background basis hs hη hδseed hε q bLin b
      hsq hLin hb hq (show 0 ≤ max Ccore 2 from (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _))
  let δparent := min δseed (annularDensityThreshold*(3/4)/4)
  have radialSize : 0 < δparent ∧ δparent ≤ δ ∧
      δparent ≤ annularDensityThreshold*(3/4)/4 ∧ 21*δparent ≤ min εcore 1 := by
    refine ⟨lt_min hδseed (div_pos (mul_pos annularDensityThreshold_pos (by norm_num)) (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _),min_le_right _ _,?_⟩
    have h : δparent ≤ min εcore 1/21 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h]
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  refine ⟨max Ccore 2,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    le_max_right _ _,hMajor,radialSize.1,radialSize.2.1,radialSize.2.2.1,
    hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hPacketCost,?_⟩
  intro Bparent hBparent
  have hB : 0 ≤ Bparent := by
    have h := (le_max_left _ _).trans hBparent
    linarith only [h,hState,hWeighted]
  obtain ⟨E,hE,seed⟩ := selected Bparent hBparent
  choose Cprofile hProfile complete using (fun N : ℕ =>
    profiles (max 2 N) (le_max_left _ _) hRm hL hFlow hWeighted.le hPacketCost.le hB hC₁.le)
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  refine ⟨E,Cprofile,hE,hProfile,?_⟩
  filter_upwards [seed,small] with μ entry hμSmall
  intro X z Tseed S T ℓ Rw G K Pparent Rmean
  rcases entry with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground⟩
  refine ⟨hμ,hμSmall.le,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,?_⟩
  intro N hN
  have actual := complete N 101 (by norm_num) ray hμ hμSmall.le hCh.le
    radialSize.1.le radialSize.2.2.2 hRw ((by norm_num : (7:ℝ) ≤ 12000).trans hX) hWindow.le
    hStateClass hRadial hHess hInverse hBackground hTheta hChild hPacket
  change FirstOuterRayCompletedProfilesAtCost ray hμ (max 2 N) Rmean
    (finiteSoundProfileLevelMajorant Cmajor (max 2 N) 101 (max 2 N-2)*(Cprofile N*z)) at actual
  simpa only [max_eq_right hN] using actual

end ChaplyginBlowup.Seed
