import ChaplyginBlowup.FirstPacketSelectedSeedNewtonInputs
import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius

/-! The first Newton correction on the actual selected parent and finite
sound sum, at a single physical radius and the manuscript frequency. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame Helmholtz

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 25000000 in
/-- Change the assertion on the same finite sum, with the ray and every
coefficient of its selected prefix fixed. -/
theorem FirstOuterRayPreparedNewtonData.mono
    {μ S ℓ K : ℝ} {u : Flow} {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)}
    {hμ : 0 < μ} {N b : ℕ} {hb : 6 ≤ b} {R U freq : ℝ} {hf : 1 ≤ freq}
    {Pparent P₀ Yquarter ε : ℝ} {pre post : (SpaceTime → SoundState) → Prop}
    (prepared : FirstOuterRayPreparedNewtonData (u := u) ray hμ N b hb R U freq hf Pparent P₀ Yquarter ε pre)
    (applyAt : ∀ Z, pre Z → post Z) :
    FirstOuterRayPreparedNewtonData (u := u) ray hμ N b hb R U freq hf Pparent P₀ Yquarter ε post := by
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,atSum,
    low,graphs,radial,phase⟩ := prepared
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,
    applyAt _ atSum,low,graphs,radial,phase⟩

/-- The spatial price and the exact physical flow for one and the same
finite sound sum at the selected correction radius. -/
def FirstPacketCorrectedStateOnFiniteSum {T freq R : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (μ X z Ch εsolver Csolver Bphys γ Cq Dq : ℝ) (Z : SpaceTime → SoundState) : Prop :=
  FirstPacketSpatialHessianBounds T μ X z (max Ch 96) (1/16) Z ∧
  ∃ corrected : Flow, FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z corrected
    2 (1/32) 1 εsolver Csolver Bphys γ Cq Dq

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_exact_seed_with_first_packet_exact_state_flow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) :
    let Rm : ℝ := s+11+s/η
    ∃ (Bphys γ εsolver Csolver Cq Dq : ℝ) (Nmin : ℕ),
      0 ≤ Bphys ∧ 0 < γ ∧ 0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    let ε := min εsolver (εcap:ℝ)
    ∃ Cparent Cmajor δparent C₀ C₁ Eslow L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      2 ≤ Cparent ∧ 1 ≤ Cmajor ∧ 0 < δparent ∧ δparent ≤ δ ∧
      δparent ≤ annularDensityThreshold*(3/4)/4 ∧ 7*δparent ≤ ε/2 ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 1 ≤ Eslow ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ Bparent : ℝ,
        max (1+Kstate+Cweighted)
          (510+Cweighted+Cflow+C₀*(1+Cweighted)+Real.log (1+max Cparent massEstimateConstant)) ≤ Bparent →
        ∃ Dparent : ℝ, Bparent ≤ Dparent ∧ 1 ≤ Dparent ∧
        ∃ (E : ℝ) (Cprofile : ℕ → ℝ), 1 ≤ E ∧ (∀ N, 1 ≤ Cprofile N) ∧
        ∀ N : ℕ, Nmin ≤ N →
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
                2 ≤ outerLayerFrequency z 0 ∧ max (max Rw Rmean) (max T 1) ≤ Rcorr ∧ Rcorr ≤ P₀^(276:ℕ) ∧
                FirstOuterRayPreparedNewtonData (u := old.flow) ray hμ N b
                  ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) Rmean
                  (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                  (outerLayerFrequency z 0) hf Pparent P₀ Yquarter ε
                  (FirstPacketCorrectedStateOnFiniteSum ray.time_pos hf hRcorr q bLin b
                    ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb))
                    N μ X z Ch εsolver Csolver Bphys γ Cq Dq) := by
  intro Rm
  obtain ⟨Bphys,γ,hPhys,hγ,select⟩ := exists_exact_seed_with_first_packet_newton_inputs basis hs hη hδ
    (Ctrial := 2) (κ₀ := 1/32) (Qmax := 1) (by norm_num) (by norm_num) q bLin b hsq hLin hb hq
  obtain ⟨εsolver,Csolver,Cq,Dq,Nmin,hε,hSolver,hCq,hDq,hOrder,solve⟩ :=
    exists_packet_exact_state_flow_of_reflected_newton_inputs basis
      (Cinv := 2) (κ₀ := 1/32) (Qmax := 1) (Bphys := Bphys) (by norm_num) (by norm_num) (by norm_num)
      hγ.le q bLin b hLin hb hq
  refine ⟨Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hPhys,hγ,hε,hSolver,hCq,hDq,hOrder,?_⟩
  intro ε
  have hsmall : 0 < ε := lt_min hε εcap.property.1
  have moment : ε^(4/3:ℝ) ≤ 1 := Real.rpow_le_one hsmall.le ((min_le_right εsolver (εcap:ℝ)).trans εcap.property.2) (by norm_num)
  obtain ⟨Cparent,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hδrad,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacket,selected⟩ := select hsmall hSolver.le moment (ηcurv := 1/16)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Cparent,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    hInv,hMajor,hδparent,hδle,hδthreshold,hδrad,hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,
    hProp,hTime,hPacket,?_⟩
  intro Bparent required
  obtain ⟨Dparent,hBD,hD,E,Cprofile,hE,hProfile,seed⟩ := selected Bparent required
  refine ⟨Dparent,hBD,hD,E,Cprofile,hE,hProfile,?_⟩
  intro N hCut
  have hN : 6 ≤ N := (le_max_left 6 _).trans (hOrder.trans hCut)
  filter_upwards [seed N hN] with μ entry
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  rcases entry with ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacketClass,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete,hf,Rcorr,hRcorr,lower,upper,packet⟩
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 12000).trans hX) (by norm_num)
  have hf₂ : 2 ≤ outerLayerFrequency z 0 := by
    change 2 ≤ Real.exp (z^(3/2:ℝ))
    linarith only [Real.one_le_rpow hz (by norm_num : (0:ℝ) ≤ 3/2),Real.add_one_le_exp (z^(3/2:ℝ))]
  have hTR : T ≤ Rcorr := (le_max_left T 1).trans ((le_max_right _ _).trans lower)
  refine ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,hPacketClass,hLeadingRadial,hSlowBound,
    hVelocity,hInverse,hBackground,complete,hf,Rcorr,hRcorr,hf₂,lower,upper,packet.mono ?_⟩
  intro Z input
  exact ⟨input.1,solve ray.time_pos hf₂ hRcorr hTR N hCut Z (min_le_left εsolver (εcap:ℝ)) input.2⟩

end ChaplyginBlowup.Seed
