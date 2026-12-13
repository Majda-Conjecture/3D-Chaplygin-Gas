import ChaplyginBlowup.FirstPacketSelectedSeedNewtonRadialMargin
import ChaplyginBlowup.FirstPacketRadialPrefixTrialAtMach
import ChaplyginBlowup.FirstPacketSpatialHessianOnActualParent
import ChaplyginBlowup.FirstPacketReflectedNewtonInputs

/-! An actual finite first packet on the selected exact parent with the
spatial curvature and the reflected Newton inputs for its own weighted
base. The solver exponents are fixed before the admissible tolerances. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_exact_seed_with_first_packet_newton_inputs
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {Ctrial κ₀ Qmax : ℝ} (hTrial : 1 ≤ Ctrial) (hk₀ : 0 ≤ κ₀)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε Csolver ηcurv : ℝ}, 0 < ε → 0 ≤ Csolver → ε^(4/3:ℝ) ≤ Qmax →
      0 < ηcurv → ηcurv < 1/8 → κ₀ ≤ ηcurv →
    ∃ Cparent Cmajor δparent C₀ C₁ Eslow L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      2 ≤ Cparent ∧ 1 ≤ Cmajor ∧ 0 < δparent ∧ δparent ≤ δ ∧
      δparent ≤ annularDensityThreshold*(3/4)/4 ∧ 7*δparent ≤ ε/2 ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 1 ≤ Eslow ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ Bparent : ℝ,
        max (1+Kstate+Cweighted)
          (510+Cweighted+Cflow+C₀*(1+Cweighted)+Real.log (1+max Cparent massEstimateConstant)) ≤ Bparent →
        ∃ Dparent : ℝ, Bparent ≤ Dparent ∧ 1 ≤ Dparent ∧
        ∃ (E : ℝ) (Cprofile : ℕ → ℝ), 1 ≤ E ∧ (∀ N, 1 ≤ Cprofile N) ∧
        ∀ N : ℕ, 6 ≤ N →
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
          let Pparent := Real.exp (Dparent*G)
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
                (Real.exp (Dparent*G)) E z ∧
              FirstOuterSeedParentInverseBudget bLin old.flow T G Cweighted Cflow Cparent C₁
                (Real.exp (Dparent*G)) ∧
              FirstOuterSeedClosedInverseBackground T μ X Ch old.flow ∧
              (∀ M : ℕ, 2 ≤ M →
                FirstOuterRayPreparedPhaseSumAtCost ray hμ M Rmean
                  (finiteSoundProfileLevelMajorant Cmajor M 101 (M-2)*(Cprofile M*z))) ∧
              ∃ (hf : 1 ≤ outerLayerFrequency z 0) (Rcorr : ℝ) (hRcorr : 1 ≤ Rcorr),
                max (max Rw Rmean) (max T 1) ≤ Rcorr ∧ Rcorr ≤ P₀^(276:ℕ) ∧
                FirstOuterRayPreparedNewtonData (u := old.flow) ray hμ N b
                  ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) Rmean
                  (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                  (outerLayerFrequency z 0) hf Pparent P₀ Yquarter ε (fun Z =>
                    FirstPacketSpatialHessianBounds T μ X z (max Ch 96) ηcurv Z ∧
                    FirstPacketReflectedNewtonInputsAtRadius ray.time_pos hf hRcorr bLin b
                      ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb))
                      N Z Ctrial κ₀ Qmax ε Csolver Bphys γ) := by
  intro Rm
  obtain ⟨Bphys,γ,hPhys,hγ,exponents⟩ := exists_first_packet_radial_prefix_trial_exponents
    (Qmax := Qmax) hTrial hk₀ bLin b hLin (by omega)
  refine ⟨Bphys,γ,hPhys,hγ,?_⟩
  intro ε Csolver ηcurv hε hSolver hQmax hCurv hCurv₈ hκ
  have actualSeed := exists_exact_seed_with_first_packet_newton_radial_margin basis hs hη hδ hε
    q bLin b hsq hLin hb hq
  rcases actualSeed with ⟨Cparent,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hδrad,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacket,selected⟩
  refine ⟨Cparent,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hδrad,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacket,?_⟩
  intro Bparent required
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  obtain ⟨Dparent,hBD,hD,trials⟩ := exponents hRm hL hFlow hWeighted.le
    (show 0 ≤ max Ch 96 from hCh.le.trans (le_max_left Ch 96)) hε hSolver hQmax hCurv hCurv₈ hκ Bparent
  obtain ⟨E,Cprofile,hE,hProfile,seed⟩ := selected Dparent (required.trans hBD)
  refine ⟨Dparent,hBD,hD,E,Cprofile,hE,hProfile,?_⟩
  intro N hN
  let prefCost := finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*Cprofile N
  filter_upwards [seed N (by omega),trials E hE N hN prefCost,
    eventually_first_packet_spatial_hessian_on_actual_parent N (by omega) (Cprofile := prefCost)
      hRm hL hFlow hWeighted.le hTime.le (zero_le_one.trans hD) hCh.le hCurv] with μ entry atMach atHessian
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  rcases entry with ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacketClass,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete,hf,radial⟩
  have clock : 1+T+T⁻¹ ≤ Pparent := by
    obtain ⟨_hT,_Bg,_weak,_rep,_cPath,_vPath,inputs⟩ := hInverse
    obtain ⟨_H,_r,_A,_hH,_hr,_hA,_cost,_order,_hP,parentClock,_⟩ :=
      inputs (Function.uncurry old.flow.v) (fun _ _ => rfl)
    exact parentClock
  rcases atMach ray.time_pos hWindow.le clock with ⟨Rcorr,hRcorr,lower,upper,applyTrial⟩
  have coefficient : finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z) ≤ prefCost*z :=
    (mul_assoc _ _ _).symm.le
  have conditional := applyTrial ray hμ hf hTheta hChild hStateClass coefficient radial
  rcases conditional with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,fromHessian,
    low,graphs,radialNew,phase⟩
  refine ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacketClass,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete,hf,Rcorr,hRcorr,lower,upper,
    F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,?_,low,graphs,radialNew,phase⟩
  intro Vsum Zsum
  have hessian := atHessian ray hRw hWindow hTarget hTheta hσ hChild hHess hStateClass hTimeClass hInverse
    leading P cost coefficient (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩) second
  have trial := fromHessian hessian
  obtain ⟨_sOld,_sφ,_sm,_sV,smooth,_sQ,_per,_residual,symmetric,_⟩ :=
    phase (freq := outerLayerFrequency z 0) (zero_lt_one.trans_le hf).ne'
  exact ⟨hessian,trial.reflected_newton_inputs smooth.continuousOn symmetric⟩

end ChaplyginBlowup.Seed
