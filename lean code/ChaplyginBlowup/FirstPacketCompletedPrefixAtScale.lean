import ChaplyginBlowup.FirstPacketActualCompletedPrefix
import ChaplyginBlowup.FirstPacketPrimitiveBudgetAtScale
import ChaplyginBlowup.FirstPacketClosedProfileIdentification

/-! Construct the actual complete first-packet prefix on the original
parent with a logarithmic cost chosen before the Mach number. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_first_packet_completed_prefix_at_scale
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ ε C Cmajor : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ Cmajor ∧
    ∀ N : ℕ, 2 ≤ N →
    ∀ {Rm L Cf Cw Cpacket Bparent C₁ : ℝ}, 0 < Rm → 1 ≤ L → 0 ≤ Cf → 0 ≤ Cw →
      0 ≤ Cpacket → 0 ≤ Bparent → 0 ≤ C₁ →
      ∃ Cprofile : ℝ, 1 ≤ Cprofile ∧ ∀ degree : ℕ, 101 ≤ degree →
      ∀ {μ δ Ch Rw Bprop : ℝ} {b : ℕ} {u : Flow},
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let Tseed := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let T := S/μ
        let G := 1+(1+Rm)*Real.log (X^L)
        let K := Real.exp (Cf*G)
        let ℓ := Real.exp (-8*z)
        let Pparent := Real.exp (Bparent*G)
        ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v),
          ∀ hμ : 0 < μ, μ ≤ 1 → 0 ≤ Ch → 0 ≤ δ → 21*δ ≤ min ε 1 → 1 ≤ Rw → 7 ≤ X → T ≤ Tseed →
          FirstOuterSeedState true T Tseed (X^L) Rw G b u (Cw*G) →
          SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) u →
          SeedMachEnthalpyHessianBound Tseed μ X Ch u →
          FirstOuterSeedParentInverseBudget bLin u T G Cw Cf (max C 2) C₁ Pparent →
          FirstOuterSeedClosedInverseBackground T μ X Ch u →
          ray.data.Θ ≤ 4*X^2 → ray.data.hchild = outerShearSize z 1 →
          FirstOuterRayPacketCylinderWordClass ray (fun w => (u.ρ w.1 w.2)⁻¹) Rw Bprop (Cpacket*(G+8*z)) →
          ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
            (hEnd : μ*T ≤ ray.data.time ray.data.H) (a : SpaceTime → Space) (V : ℕ → SoundProfile),
            let g := geometryActivationWeight geometry hμ.le hEnd
            let amp (t : Icc (0:ℝ) T) := ray.data.amplitude*g t
            FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a V ∧
            (∀ t, 0 < g t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) ∧
            g (leftEndpoint ray.time_pos.le) = 1 ∧
            let Rmean := max Rw (Pparent^45)
            let X₀ (w : SpaceTime) := ray.maps w.1 w.2
            let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
            let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
            let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
            let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
            let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
            let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
            let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
            let U := Lmajor (N-2)*(Cprofile*z)
            ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X₀ normal
                (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
              (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
                P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
                  soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
              (∀ (t : Icc (0:ℝ) T) x β, (P.oscillation 2 ((t,x),β)).snd =
                (2*⟪normal (t,x),velocityJacobian (Function.uncurry u.v) (t,x) (a (t,x))⟫_ℝ/
                  ((u.ρ t x)⁻¹*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
              P.CommonCostBound U U := by
  obtain ⟨ε,C,Cmajor,hε,hC,hMajor,complete⟩ := exists_first_packet_actual_completed_prefix basis bLin hbLin
  refine ⟨ε,C,Cmajor,hε,hC,hMajor,?_⟩
  intro N hN
  obtain ⟨Cder,hCder,build⟩ := complete N hN
  intro Rm L Cf Cw Cpacket Bparent C₁ hRm hL hCf hCw hCpacket hBparent hC₁
  obtain ⟨Cprofile,hProfile,pay⟩ := exists_first_packet_primitive_budget_at_scale N
    hRm hL hCf hCw hCpacket hCder.le hBparent hC₁
  refine ⟨Cprofile,hProfile,?_⟩
  intro degree hDegree μ δ Ch Rw Bprop b u X z Tseed S T G K ℓ Pparent ray hμ hμ₁ hCh hδ
    hSmall hRw hX hWindow state radial hessian budget background hTheta hChild packet
  have hz : 0 ≤ z := Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 7).trans hX) _
  have hG : 0 ≤ G := zero_le_one.trans (le_add_of_nonneg_right (mul_nonneg
    (by linarith only [hRm]) (Real.log_nonneg (Real.one_le_rpow
      ((by norm_num : (1:ℝ) ≤ 7).trans hX) (zero_le_one.trans hL)))))
  obtain ⟨coeff,Φ,Hb,rb,Ab,H,r,A,Ljet,same,hHb,hrb,hAb,costBg,hH,hr,hA,hLjet,costDer,
    F,F₁,Z,Z₁,geometry,hEnd,a,V,Hp,rp,Ap,leading,hg,hg₀,hHp,hrp,hAp,costPacket,
    P,_hPA,_hPr,parity,secondSound,cost⟩ := build degree hDegree ray hμ (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz))
      hCh (mul_nonneg hCf hG) hδ hSmall hRw hWindow state radial hessian budget background packet
  have xiBounds := pay hμ hμ₁ ray hX hWindow hTheta hChild hRw
    hHb hrb hAb costBg hH hr hA hLjet costDer hHp hrp hAp costPacket
  obtain ⟨Q,hMean,hOsc,_hQA,_hQr,_hMeanCap,_hOscCap,hCost⟩ :=
    ray.exists_same_prefix_on_original_parent coeff Φ same P
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,Q,?_,?_,?_⟩
  case refine_2 =>
    intro t x β
    simpa only [hOsc,coeff.sound_eq (show ((t:ℝ),x) ∈ Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
      from ⟨t.property,mem_univ x⟩),velocityJacobian,
      eq_spatial_slice_of_eqOn coeff.velocity_agree t.property] using secondSound t x β
  case refine_3 =>
    exact (hCost _ _).mpr (cost.mono
      (mul_le_mul_of_nonneg_left xiBounds.2
        (zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2))))
      (mul_le_mul_of_nonneg_left xiBounds.1
        (zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)))))
  case refine_1 => simpa only [hMean,hOsc] using parity

end ChaplyginBlowup.Seed
