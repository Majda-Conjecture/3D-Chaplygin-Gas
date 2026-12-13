import ChaplyginBlowup.FirstPacketExactOuterChildOnRay

/-! The first two exact outer layers and the actual packet comparing them.
The parent controls, child flow, weighted correction and center clock
are chosen on one physical slab. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_corrected_outer_child_at_mach
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) :
    let Rm := s+11+s/η
    ∃ (Bphys γ εsolver Csolver Cq Dq : ℝ) (Nmin : ℕ),
      0 ≤ Bphys ∧ 0 < γ ∧ 0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∃ (Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ) (Cprofile : ℕ → ℝ),
      1 ≤ Cmajor ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧
      0 < Cweighted ∧ 0 < Ctime ∧ 1 ≤ Dparent ∧ 1 ≤ E ∧ (∀ n, 1 ≤ Cprofile n) ∧
      ∀ N : ℕ, Nmin ≤ N → ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X : ℝ := μ^(-1/(Rm*L))
        let z : ℝ := X^(1/4:ℝ)
        let Tseed := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let T := S/μ
        let ℓ := Real.exp (-8*z)
        let Rw := μ⁻¹*X^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X^L)
        let K := Real.exp (Cflow*G)
        let Pparent := Real.exp (Dparent*G)
        let Rmean := max Rw (Pparent^(45:ℕ))
        let P₀ := 4*max (Pparent^(2:ℕ)) (Real.exp (E*z))
        let Yquarter := Real.exp (z^(3/2:ℝ)/4)
        ∃ hμ : 0 < μ, μ ≤ 1 ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧ ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound Tseed μ Kstate old.flow ∧ SeedMachEnthalpyHessianBound Tseed μ X Ch old.flow ∧
          T < Tseed ∧ FirstOuterSeedState true T Tseed (X^L) Rw G b old.flow (Cweighted*G) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ray.data.Θ ≤ 4*X^(2:ℕ) ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧
            ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2 ∧
            ray.data.nextTilt*(outerFrameScale z 1)^(2:ℕ) ∈ Icc (1/2:ℝ) 2 ∧
            FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
            ∃ (hf : 1 ≤ outerLayerFrequency z 0) (Rcorr : ℝ) (hRcorr : 1 ≤ Rcorr),
              2 ≤ outerLayerFrequency z 0 ∧ max (max Rw Rmean) (max T 1) ≤ Rcorr ∧ Rcorr ≤ P₀^(276:ℕ) ∧
              FirstPacketExactOuterChildOnRay (old := old) ray hμ hf hRcorr q bLin b
                ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N Rmean
                (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                Pparent P₀ Yquarter (min εsolver (εcap:ℝ)) X Ch εsolver Csolver Bphys γ Cq Dq := by
  intro Rm
  obtain ⟨Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hPhys,hγ,hε,hC,hCq,hDq,hOrder,selection⟩ :=
    exists_exact_seed_with_first_packet_exact_state_flow basis hs hη hδ q bLin b hsq hLin hb hq εcap
  refine ⟨Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hPhys,hγ,hε,hC,hCq,hDq,hOrder,?_⟩
  obtain ⟨Cparent,Cmajor,δparent,C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cpacket,
    _hInv,hMajor,_hδparent,_hδle,_hδthreshold,_hδrad,_hC₀,_hC₁,_hSlow,hL,hInit,hState,hCh,hFlow,
    hWeighted,_hProp,hTime,_hPacket,parents⟩ := selection
  obtain ⟨Dparent,_dominates,hD,E,Cprofile,hE,hProfile,seed⟩ := parents _ le_rfl
  refine ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,?_⟩
  intro N hCut
  filter_upwards [seed N hCut] with μ entry
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  obtain ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,_radial,hWindow,_hRw,_hG,hStateClass,
    ray,hTarget,hChild,hTheta,hσ,hCoupling,hTilt,hTimeClass,_packetClass,_leadingRadial,_slowBound,
    _velocity,_inverse,_background,_complete,hf,Rcorr,hRcorr,hf₂,lower,upper,packet⟩ := entry
  have oneX : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hz : 0 < z := zero_lt_one.trans_le (Real.one_le_rpow oneX (by norm_num : (0:ℝ) ≤ 1/4))
  have scale : z^4 = X := by
    change (X^(1/4:ℝ))^4 = X
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans oneX)]
    norm_num
  refine ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,?_⟩
  have thetaAtScale : ray.data.Θ ≤ 4*(z^4)^2 :=
    hTheta.trans_eq (congrArg (fun r : ℝ => 4*r^2) scale).symm
  exact FirstOuterRayPreparedNewtonData.first_corrected_outer_child ray hμ hz hOld hTarget
    (by rw [hTarget]) thetaAtScale hCoupling hTilt packet

end ChaplyginBlowup.Seed
