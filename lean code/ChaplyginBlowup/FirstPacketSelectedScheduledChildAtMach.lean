import ChaplyginBlowup.FirstPacketSelectedExactOuterChild
import ChaplyginBlowup.FirstPacketScheduledChildDerivativeClass

/-! The first physical child selected from the manuscript seed has the
scheduled derivative estimates on the same Newton flow and weight radius. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
/-- The finite prefix, the exact child and its closed physical jet bounds. -/
def FirstPacketScheduledExactChildOnRay
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
    {R : ℝ} (hf : 1 ≤ outerLayerFrequency z 0) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ) : Prop :=
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  ∃ child : ExactOuterLayer μ z 1, IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N
    Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child ∧
    FirstOuterScheduledParticleFlow (S/μ) R (outerFastScale z 1)
      ((dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))) child.flow

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_corrected_outer_child_scheduled_jets_at_mach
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
              FirstPacketScheduledExactChildOnRay (old := old) ray hμ hf hRcorr q bLin b
                ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N Rmean
                (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
                Pparent P₀ Yquarter (min εsolver (εcap:ℝ)) X Ch εsolver Csolver Bphys γ Cq Dq := by
  intro Rm
  obtain ⟨Cw,C₀,_hCw,_hC₀,scheduled⟩ := exists_first_outer_child_scheduled_physical_jets
  obtain ⟨Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hPhys,hγ,hε,hC,hCq,hDq,hOrder,selection⟩ :=
    exists_first_corrected_outer_child_at_mach basis hs hη hδ q bLin b hsq hLin hb hq εcap
  refine ⟨Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hPhys,hγ,hε,hC,hCq,hDq,hOrder,?_⟩
  obtain ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,seed⟩ := selection
  refine ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,?_⟩
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  let Corder := C₀*(1+(Cw+dLow*Bphys+3))
  let Lorder := 16*(1+Corder)
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have growX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
    (mul_pos hRm (zero_lt_one.trans_le hL)))
  have growZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp growX
  have growY := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).comp growZ
  have gate := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp growY).eventually
    (eventually_ge_atTop Lorder)
  intro N hCut
  filter_upwards [seed N hCut,gate] with μ entry paid
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  obtain ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,child,cert⟩ := entry
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 12000).trans hX) (by norm_num)
  have hTR : T ≤ Rcorr := (le_max_left T 1).trans ((le_max_right _ _).trans lower)
  have jets := scheduled ray hμ hz hPhys hγ.le hTR upper child cert
    (Corder := Corder) (Lorder := Lorder) le_rfl le_rfl paid
  exact ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,child,cert,jets⟩

end ChaplyginBlowup.Seed
