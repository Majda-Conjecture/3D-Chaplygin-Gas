import ChaplyginBlowup.FirstPacketSelectedNextParentAtMach
import ChaplyginBlowup.FirstCorrectedChildCurvatureAtMach

/-! The selected first Newton child supplies the second packet with its
actual parent state, particle flow, and distinct physical curvature bounds. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
/-- Original finite prefix, next particle window and exact curvature on one child. -/
def FirstPacketNextParentWithCurvature
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
    {R : ℝ} (hf : 1 ≤ outerLayerFrequency z 0) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq Cnext : ℝ) : Prop :=
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  ∃ child : ExactOuterLayer μ z 1, IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N
    Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child ∧
    FirstChildOnNextPacketWindow child (S/μ) R
      ((dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))) Cnext ∧
    ExactPhysicalPacketCurvature (S/μ)
      ((max Ch 96+2*max Ch 96*(64*Real.exp 6+1)+3)*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_corrected_child_physical_curvature_at_mach
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) :
    let Rm := s+11+s/η
    ∃ (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ) (Nmin : ℕ),
      0 < Cnext ∧ 0 ≤ Bphys ∧ 0 < γ ∧ 0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧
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
              FirstPacketNextParentWithCurvature (old := old) ray hμ hf hRcorr q bLin b
                ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N Rmean
                (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                Pparent P₀ Yquarter (min εsolver (εcap:ℝ)) X Ch εsolver Csolver Bphys γ Cq Dq Cnext := by
  intro Rm
  obtain ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hC,hCq,hDq,hOrder,selection⟩ :=
    exists_first_corrected_child_next_parent_at_mach basis hs hη hδ q bLin b hsq hLin hb hq εcap
  refine ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hC,hCq,hDq,hOrder,?_⟩
  obtain ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,select⟩ := selection
  refine ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,?_⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have curvature := eventually_first_corrected_child_physical_curvature_at_mach (mul_pos hRm (zero_lt_one.trans_le hL)) Ch
  have q₂ : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ (q:ℝ) by linarith only [hs,hsq])
  intro N hCut
  filter_upwards [select N hCut,curvature] with μ entry paid
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  obtain ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,packet⟩ := entry
  obtain ⟨child,cert,window⟩ := packet
  refine ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,child,cert,window,?_⟩
  exact paid ray hμ q₂ hWindow.le cert

end ChaplyginBlowup.Seed
