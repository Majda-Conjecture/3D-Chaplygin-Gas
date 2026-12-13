import ChaplyginBlowup.FirstPacketSelectedSeedNewtonFlow
import ChaplyginBlowup.FirstPacketPreparedNewtonRadialAtCost
import ChaplyginBlowup.FirstPacketMeanRadiusAtScale

/-! The selected actual seed and its same first-packet physical graph
retain the actual flow and now carry the radial feedback margin. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_exact_seed_with_first_packet_newton_radial_margin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ Cinv Cmajor δparent C₀ C₁ Eslow L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      2 ≤ Cinv ∧ 1 ≤ Cmajor ∧ 0 < δparent ∧ δparent ≤ δ ∧
      δparent ≤ annularDensityThreshold*(3/4)/4 ∧ 7*δparent ≤ ε/2 ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 1 ≤ Eslow ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ Bparent : ℝ,
        max (1+Kstate+Cweighted)
          (510+Cweighted+Cflow+C₀*(1+Cweighted)+Real.log (1+max Cinv massEstimateConstant)) ≤ Bparent →
        ∃ (E : ℝ) (Cprofile : ℕ → ℝ), 1 ≤ E ∧ (∀ N, 1 ≤ Cprofile N) ∧
        ∀ N : ℕ, 2 ≤ N →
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
          let P₀ : ℝ := 4*max (Pparent^2) (Real.exp (E*z))
          let Yquarter : ℝ := Real.exp (z^(3/2:ℝ)/4)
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
              (∀ M : ℕ, 2 ≤ M →
                FirstOuterRayPreparedPhaseSumAtCost ray hμ M Rmean
                  (finiteSoundProfileLevelMajorant Cmajor M 101 (M-2)*(Cprofile M*z))) ∧
              ∃ hf : 1 ≤ outerLayerFrequency z 0,
                FirstOuterRayPreparedNewtonRadialAtCost (u := old.flow) ray hμ N b
                  ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) Rmean
                  (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                  (outerLayerFrequency z 0) hf Pparent P₀ Yquarter ε := by
  intro Rm
  obtain ⟨Cinv,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacketCost,selected⟩ :=
    exists_exact_seed_with_first_packet_newton_flow basis hs hη
      (lt_min hδ (div_pos hε (by norm_num : (0:ℝ) < 14))) hε q bLin b hsq hLin hb hq
  have radialSize : δparent ≤ δ ∧ 7*δparent ≤ ε/2 :=
    ⟨hδle.trans (min_le_left _ _),by
      have bound := hδle.trans (min_le_right _ _)
      linarith only [bound]⟩
  refine ⟨Cinv,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,radialSize.1,hδthreshold,radialSize.2,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacketCost,?_⟩
  intro Bparent hBparent
  obtain ⟨E,Cprofile,hE,hProfile,seed⟩ := selected Bparent hBparent
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have hB : 0 ≤ Bparent := by
    have bound := (le_max_left _ _).trans hBparent
    linarith only [bound,hState,hWeighted]
  let Cradius := 4*(Rm*L+9034)+45*Bparent*(1+4*(1+Rm)*L)
  have hRadiusCost : 0 ≤ Cradius := by dsimp only [Cradius]; positivity
  refine ⟨E,Cprofile,hE,hProfile,fun N hN => ?_⟩
  filter_upwards [seed N hN,
    eventually_first_packet_prepared_newton_radial_at_cost b (by omega) N hN
      (Cprofile := finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*Cprofile N)
      hRm hL hFlow hWeighted.le (zero_le_one.trans hSlow) hRadiusCost hε] with μ entry radial
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  rcases entry with ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete,hf,flow⟩
  obtain ⟨_hT,A,_cPath,_vPath,_equations,range,_curvature,_effective,_κ⟩ := hBackground
  have radiusBound : Rmean ≤ Real.exp (Cradius*z) :=
    first_packet_mean_radius_le_exp_at_scale hμ hRm hL hB
      ((by norm_num : (1:ℝ) ≤ 12000).trans hX)
  exact ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,⟨_hT,A,_cPath,_vPath,_equations,range,_curvature,_effective,_κ⟩,complete,hf,
    radial ray A hμ hf hRw (le_max_left _ _) hWindow.le hStateClass hTheta hChild
      hRadial radialSize.2 range hLeadingRadial radiusBound
      (fun {a V} leading => hSlowBound leading) (by rw [mul_assoc]) flow⟩

end ChaplyginBlowup.Seed
