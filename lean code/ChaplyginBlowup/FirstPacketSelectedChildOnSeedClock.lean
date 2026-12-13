import ChaplyginBlowup.FirstPacketSelectedCurvedParentAtMach
import ChaplyginBlowup.FirstCorrectedChildHistoryCurvature
import ChaplyginBlowup.FirstPacketExactChildRadialEnvelope

/-! Fix the solver and derivative constants before the desired smallness
on the full seed clock and before choosing a single physical Mach number. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
/-- The same child supplies the next physical inverse and the slow-time ray history. -/
def FirstPacketNextParentOnSeedClock
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
    {R : ℝ} (hf : 1 ≤ outerLayerFrequency z 0) (hR : 1 ≤ R) (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq Cnext seedTime budget δradial : ℝ) : Prop :=
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  ∃ child : ExactOuterLayer μ z 1, IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N
    Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child ∧
    FirstChildOnNextPacketWindow child (S/μ) R
      ((dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))) Cnext ∧
    ExactPhysicalPacketCurvature (S/μ)
      ((max Ch 96+2*max Ch 96*(64*Real.exp 6+1)+3)*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow ∧
    SlowPacketHistoryCurvature μ S seedTime
      ((max Ch 96+2*max Ch 96*(64*Real.exp 6+1)+3)*outerShearSize z 0*outerShearSize z 1) budget child.flow ∧
    SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δradial) child.flow ∧
    |child.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
/-- All fields selected at one Mach number, including the free slow-time budget. -/
def SelectedFirstChildOnSeedClock (s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ)
    (Cprofile : ℕ → ℝ) (Cnext Bphys γ εsolver Csolver Cq Dq : ℝ)
    (q bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (budget μ : ℝ)
    (εcap : Ioc (0:ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩) : Prop :=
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
        FirstPacketNextParentOnSeedClock (old := old) ray hμ hf hRcorr q bLin b
          hb N Rmean
          (finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z))
          Pparent P₀ Yquarter (min εsolver (εcap:ℝ)) X Ch εsolver Csolver Bphys γ Cq Dq Cnext
          (6*X^(-(498:ℝ))) budget (3*(εcap:ℝ))

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_corrected_child_on_seed_history_clock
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
      ∀ N : ℕ, Nmin ≤ N → ∀ budget : ℝ, 0 < budget → ∀ᶠ μ : ℝ in 𝓝[>] 0,
        SelectedFirstChildOnSeedClock s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E
          Cprofile Cnext Bphys γ εsolver Csolver Cq Dq q bLin b
          ((by decide : 6 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) N budget μ εcap := by
  intro Rm
  obtain ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hC,hCq,hDq,hOrder,selection⟩ :=
    exists_first_corrected_child_physical_curvature_at_mach basis hs hη hδ q bLin b hsq hLin hb hq εcap
  refine ⟨Cnext,Bphys,γ,εsolver,Csolver,Cq,Dq,Nmin,hNext,hPhys,hγ,hε,hC,hCq,hDq,hOrder,?_⟩
  obtain ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,select⟩ := selection
  refine ⟨Cmajor,L,Dinit,Kstate,Ch,Cflow,Cweighted,Ctime,Dparent,E,Cprofile,hMajor,hL,hInit,hState,
    hCh,hFlow,hWeighted,hTime,hD,hE,hProfile,?_⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs]) (div_pos (by linarith only [hs]) hη)
  have q₂ : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ (q:ℝ) by linarith only [hs,hsq])
  intro N hCut budget hBudget
  have hN : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left 6 _).trans (hOrder.trans hCut))
  let price := finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*Cprofile N
  let A := firstPacketRadialWeightConstant
  have hA : 0 ≤ A := by norm_num [A,firstPacketRadialWeightConstant]; positivity
  have capPos : 0 < (εcap:ℝ) := εcap.property.1
  have freqTolerance : 0 < 3*(εcap:ℝ)/(1+A) := by positivity
  have radialPay := eventually_outer_quarter_frequency_pays_mach_and_fixed_cost
    (mul_pos hRm (zero_lt_one.trans_le hL)) freqTolerance 0
  have curvature := eventually_first_corrected_child_history_curvature (price := price) hRm hL hFlow hWeighted.le
    hTime.le hState hCh.le hBudget bLin N hN
  filter_upwards [select N hCut,curvature,radialPay] with μ entry paid radialPaid
  unfold SelectedFirstChildOnSeedClock
  intro X z Tseed S T ℓ Rw G K Pparent Rmean P₀ Yquarter
  obtain ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,packet⟩ := entry
  obtain ⟨child,cert,window,physical⟩ := packet
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hRw : 1 ≤ Rw := one_le_mul_of_one_le_of_one_le
    (by simpa only [inv_one] using inv_anti₀ hμ hμ₁) (one_le_pow₀ hx)
  have coefficient : finiteSoundProfileLevelMajorant Cmajor N 101 (N-2)*(Cprofile N*z) ≤ price*z :=
    (mul_assoc _ _ _).symm.le
  refine ⟨hμ,hμ₁,hX,old,hOld,hInitial,hBounds,hHess,hWindow,hStateClass,ray,hTarget,hChild,hTheta,
    hσ,hCoupling,hTilt,hTimeClass,hf,Rcorr,hRcorr,hf₂,lower,upper,child,cert,window,physical,
    paid ray hμ q₂ hRw hWindow coefficient hTarget hTheta hσ hChild hBounds hHess hStateClass hTimeClass cert,
    ?_,?_⟩
  · have hQuarter : Yquarter ≤ outerLayerFrequency z 0 :=
      (le_self_pow₀ (radialPaid 0).2.1 (by decide : (4:ℕ) ≠ 0)).trans_eq (radialPaid 0).2.2.1
    have hErr : 6*A*(outerLayerFrequency z 0)⁻¹ ≤ (3:ℝ)/2*(εcap:ℝ) := calc
      _ = (A/2)*(12/outerLayerFrequency z 0) := by ring
      _ ≤ (A/2)*(3*(εcap:ℝ)/(1+A)) :=
        mul_le_mul_of_nonneg_left (radialPaid 0).2.2.2.1 (by positivity)
      _ = ((3:ℝ)/2*(εcap:ℝ))*(A/(1+A)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity : 0 < 1+A)).2 (le_add_of_nonneg_left zero_le_one))
    have εnonneg : 0 ≤ min εsolver (εcap:ℝ) := (lt_min hε capPos).le
    obtain ⟨B,meas,anti,non,integ,moments,derivatives⟩ := cert.spatial_radial_envelope
      (by omega) εnonneg ((le_max_left T 1).trans ((le_max_right _ _).trans lower))
      ((le_max_right Rw Rmean).trans ((le_max_left _ _).trans lower))
      window.2.2.2.2.2.1.le upper hQuarter
    refine ⟨B,meas,anti,non,integ,moments.trans (ENNReal.ofReal_le_ofReal ?_),derivatives⟩
    linarith only [hErr,min_le_right εsolver (εcap:ℝ)]
  · have frame : outerFrameScale z 0 = X := by
      change (X^(1/4:ℝ))^4 = X
      rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx)]
      norm_num
    rw [cert.2.2.2.2.2.2.1,frame]
    have hBound := ray.coupling_near_one
    rw [hσ,show (Real.sqrt ((X^2)⁻¹))^4 = ((X^2)⁻¹)^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (inv_nonneg.mpr (sq_nonneg X))],
      inv_pow,← pow_mul] at hBound
    exact hBound

end ChaplyginBlowup.Seed
