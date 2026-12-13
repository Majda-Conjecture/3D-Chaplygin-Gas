import ChaplyginBlowup.PreparedPacketCompleteChildAtPrescribedFrequency
import ChaplyginBlowup.SecondPacketExactSolverScalars
import ChaplyginBlowup.SecondPacketTrialParentMaps
import ChaplyginBlowup.SecondPacketTrialParentDerivatives
import ChaplyginBlowup.SecondPacketTrialSpatialJets
import ChaplyginBlowup.SecondPacketLeadingRadialReserve
import ChaplyginBlowup.SecondPacketCurvatureForTrial
import ChaplyginBlowup.SecondPacketCompletedPrefixCorrectionInputs
import ChaplyginBlowup.SoundProfileLeadingAmplitudeDerivative

/-! Instantiate the prescribed-frequency Newton correction on the measured
closed gradient, activation time and finite packet of a positive exact parent. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev Sobolev Helmholtz EulerPacketMovingFrame

/-- The second packet's Newton tolerance depends on the low solver data. -/
def secondPacketNewtonRadialTolerance
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) : ℝ :=
  (exists_preparedPacket_completeChild_at_prescribedFrequency basis hi hk₀ hQmax
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1) bLin bStar hLin).choose

theorem secondPacketNewtonRadialTolerance_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) :
    0 < secondPacketNewtonRadialTolerance basis hi hk₀ hQmax bLin bStar hLin := by
  obtain ⟨_Csolver,hεsolver,_⟩ :=
    (exists_preparedPacket_completeChild_at_prescribedFrequency basis hi hk₀ hQmax
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1) bLin bStar hLin).choose_spec
  exact hεsolver

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
/-- The prescribed correction uses the physical gradient on the closed packet window
and the lower bound on its actual activation time. -/
theorem exists_positive_packet_exact_correction_on_prescribed_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax η : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hη : 0 < η) (hη₈ : η < 1/8) (hκη : κ₀ ≤ η)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (gradientCost : ℝ) (hGradCost : 0 ≤ gradientCost) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let εsolver := secondPacketNewtonRadialTolerance basis hi hk₀ hQmax bLin bStar hLin
    ∃ Csolver : ℝ, 0 < Csolver ∧
    ∀ q : ℕ,
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∀ {N : ℕ}, Nmin ≤ N → ∀ (degree : ℕ) {Cmajor Ecap Er ε : ℝ},
      1 ≤ Cmajor → 0 ≤ Ecap → 0 ≤ Er → 0 < ε → ε ≤ εsolver → ε^(4/3:ℝ) ≤ Qmax →
    ∃ Rexp : ℝ, 1 ≤ Rexp ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad δ absoluteParent timeBudget : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*Uparent ≤ 1 →
      1 ≤ Rmean → Rold ≤ Real.exp (Er*z^2) → Rmean ≤ Real.exp (Er*z^2) →
      outerSlowWidth z 0 ≤ μ*child.target → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child Uparent Rold Bflow Cnext),
      FirstChildSecondCenterData child Uparent Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
      ExactPhysicalPacketCurvature Uparent absoluteParent timeBudget child.flow → timeBudget ≤ 1-4*η →
      SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow → 7*δ ≤ ε/2 →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
      1 ≤ Ugrad → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      (∀ w ∈ S, old (soundSpaceReflect w) = soundStateReflect (old w)) →
      (∀ w ∈ S, φ (soundSpaceReflect w) = -φ w) →
      (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ S ×ˢ (univ : Set ℝ),
        P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
          soundStateReflect (P.mean i w.1+P.oscillation i w)) →
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
          (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) →
      let freq := outerLayerFrequency z 1
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      ∃ (hf : 1 ≤ freq) (Rcorr : ℝ) (hRadius : 1 ≤ Rcorr),
        Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*z^2) ∧
        PreparedPacketCompleteChildOnGraph (d := 1/2) (D := 2) (ν := 1/2) (Cinv := Cinv)
          (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
          (1+Real.log freq) dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4)
          hRadius q bLin b N hLin hb Z := by
  intro d₀ k₀ dLow εsolver
  obtain ⟨Csolver,_hεsolver,hCsolver,pick⟩ :=
    (exists_preparedPacket_completeChild_at_prescribedFrequency basis hi hk₀ hQmax
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1) bLin bStar hLin).choose_spec
  refine ⟨Csolver,hCsolver,?_⟩
  intro q b hb
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,choose⟩ := pick q
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,?_⟩
  intro N hN degree Cmajor Ecap Er ε hMajor hEcap hEr hε smallε εPower
  obtain ⟨Lpacket,hLpacket,solve⟩ :=
    choose hN degree (E := 1) (Λ := 1) (Λrad := 1) (Lhist := 1) hMajor zero_le_one zero_le_one
  have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left _ _).trans (hNmin.trans hN))
  obtain ⟨Cs,hCs,scalars⟩ := exists_positive_packet_exact_solver_scalar_cost Cinv Csolver η ε Er hη hε gradientCost hGradCost
  obtain ⟨Ca,hCa,arrays⟩ := exists_second_packet_prefix_correction_coefficients
  obtain ⟨Cm,hCm,maps⟩ := exists_second_packet_trial_parent_map_cost
  obtain ⟨Cd,hCd,derivatives⟩ := exists_second_packet_trial_parent_derivative_cost
  obtain ⟨Cj,hCj,jets⟩ := exists_second_packet_trial_spatial_jet_cost N h₂
  let Cslow := 65549+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let Cbase := 1+2*Cflow+Cnext
  let Hcap := 10+Cs+Ecap+Er+Ca*(1+Cnext)+(Cm+Cd+Cj)*Cbase+(Cslow+Cj)*Ecap+Angle.period
  have hB : 0 ≤ Cbase := by unfold Cbase; linarith only [hFlow,hNext]
  have slow₀ : 0 ≤ Cslow := by unfold Cslow; positivity
  have j₀ := zero_le_one.trans hCj
  have bound : 8 ≤ Hcap ∧ Cs ≤ Hcap ∧ Ecap ≤ Hcap ∧ Er ≤ Hcap ∧ Ca*(1+Cnext) ≤ Hcap ∧
      Cm*Cbase ≤ Hcap ∧ Cd*Cbase ≤ Hcap ∧ Cj*Cbase ≤ Hcap ∧ Cslow*Ecap ≤ Hcap ∧
      Cj*Ecap ≤ Hcap ∧ Angle.period ≤ Hcap := by
    unfold Hcap
    have a₀ : 0 ≤ Ca*(1+Cnext) := mul_nonneg hCa.le (by linarith only [hNext])
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hCs,hEcap,hEr,a₀,mul_nonneg hCm.le hB,mul_nonneg hCd.le hB,mul_nonneg j₀ hB,
        mul_nonneg slow₀ hEcap,mul_nonneg j₀ hEcap,Angle.period_pos]
  refine ⟨Cs,hCs,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Lpacket*(2*Hcap))),scalars,
    eventually_second_packet_physical_support Cnext CH hNext,
    eventually_positive_packet_leading_radial_reserve Cnext CH ε gradientCost hNext hε hGradCost,
    eventually_positive_packet_signed_curvatures_of_parent_and_leading η gradientCost hη hGradCost]
    with z large scalar support radial signed
  intro μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad δ absoluteParent timeBudget
    activationTime child Φ Ψ hμ hμ₁ mach slow hR oldRadius meanRadius target flowCost window center grad physical timeBudgetLe
    parentRadial hδ T hT I S ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu D F F₁ Z₀ Z₁ geom d₀' history early peak
    a leading Peak old amp P hUA hAU hCost peakPrice amplitude common reflectOld reflectPhase reflectProfiles second freq V Z
  have hz : 1 ≤ z := (le_max_left _ _).trans large
  have hz₀ := zero_le_one.trans hz
  have zz : 1 ≤ z^2 := one_le_pow₀ hz
  let W := Hcap*z^2
  let Ξ := (2*Hcap)*z^2
  let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  let U := M*Ξ
  let E := Real.exp W
  have wpos : 1 ≤ W := (by norm_num : (1:ℝ) ≤ 8).trans
    (bound.1.trans (le_mul_of_one_le_right (by linarith only [bound.1]) zz))
  have wξ : W ≤ Ξ := by unfold W Ξ; linarith only [wpos]
  have hΞ : 1 ≤ Ξ := wpos.trans wξ
  have ξU : Ξ ≤ U := le_mul_of_one_le_left (zero_le_one.trans hΞ) (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2))
  have WU : W ≤ U := wξ.trans ξU
  have Wcap {x : ℝ} (hx : x ≤ Hcap) : x*z^2 ≤ W := mul_le_mul_of_nonneg_right hx (sq_nonneg z)
  have expCap {x : ℝ} (hx : x ≤ Hcap) : Real.exp (x*z^2) ≤ E := Real.exp_le_exp.mpr (Wcap hx)
  have eU : E ≤ Real.exp U := Real.exp_le_exp.mpr WU
  have eΞ : E ≤ Real.exp Ξ := Real.exp_le_exp.mpr wξ
  have oneE : 1 ≤ E := Real.one_le_exp (zero_le_one.trans wpos)
  have twoE : 2 ≤ E := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr wpos)
  have const {x : ℝ} (h : 0 ≤ x) (hx : x ≤ Hcap) : x ≤ E :=
    ((le_mul_of_one_le_right h zz).trans (le_add_of_nonneg_right zero_le_one)).trans
      ((Real.add_one_le_exp _).trans (expCap hx))
  have eProduct : E*E ≤ Real.exp U := by
    unfold E
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((show W+W = Ξ by unfold W Ξ; ring).trans_le ξU)
  have pairE : 1+E ≤ Real.exp U := (add_le_add oneE le_rfl).trans
    ((two_mul E).symm.le.trans ((mul_le_mul_of_nonneg_right twoE (Real.exp_nonneg _)).trans eProduct))
  have freqPay : Lpacket*Ξ ≤ Real.log freq := by
    rw [log_second_packet_frequency_eq hz₀]
    exact ((mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans large) (sq_nonneg _))).trans_eq (by ring)
  have freqPos : 0 < freq := Real.exp_pos _
  have Γcap : Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cnext*z^2 := by
    have fast : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hz₀]
      norm_num
    rw [fast]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
  have Λcap : 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cbase*z^2 := by
    unfold Cbase
    nlinarith only [flowCost,Γcap,zz,mul_le_mul_of_nonneg_left zz hFlow]
  have prefCost : Ucost ≤ W := hCost.trans (Wcap bound.2.2.1)
  have peakAfford : Peak ≤ Real.exp U := peakPrice.trans (Real.exp_le_exp.mpr (prefCost.trans WU))
  have ampNonneg : 0 ≤ Peak := (amplitude ⟨0,le_rfl,hT.le⟩).1.le.trans (amplitude _).2
  obtain ⟨P₀,hP₀,timeLow,solverLow,invLow,ηLow,massLow,velocityLow,oldLow,meanLow,
    outside,timeInv,εInv,eInv,weight,ηlog,εlog⟩ :=
    scalar hμ hμ₁ mach slow target oldRadius meanRadius window
  let Jold := μ*(gradientCost*outerShearSize z 1)
  let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
  have hJold : 0 ≤ Jold := by change 0 ≤ μ*(gradientCost*Real.exp z); positivity
  have eCs : Real.exp (Cs*z^2) ≤ Real.exp Ξ := (expCap bound.2.1).trans eΞ
  obtain ⟨L₁,Lcost,radPos,_,_,_,_⟩ := support hμ mach window center
  obtain ⟨_,_,hPfast,_,fastAmp,fastMoment⟩ := radial hμ hμ₁ mach slow window center grad hu geom history early peak
  obtain ⟨Kparent,Klead,_Kabs,hKparent,hKlead,_,parentTime,leadTime,hCurv⟩ :=
    signed hμ slow window center grad physical timeBudgetLe coeff hu geom history early peak
  obtain ⟨B,meas,anti,B₀,parentEnvelope,parentMoment⟩ :=
    center.second_packet_parent_newton_radial window parentRadial hδ coeff
  obtain ⟨H,A,r,P',hH,hA,hr,charge,qMean,qOsc,_,_,price',
    oldSmooth,phaseSmooth,normalSmooth,timeSmooth,phaseDer,timeDer,exactResidual,
    _,normalJet,timeJet,parentJet,oldWord,normalWord⟩ := arrays hμ hR window center same coeff P common
  have coefficientCost : Ca*(1+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ≤ W :=
    calc
      _ ≤ Ca*(z^2+Cnext*z^2) := mul_le_mul_of_nonneg_left (add_le_add zz Γcap) hCa.le
      _ = (Ca*(1+Cnext))*z^2 := by ring
      _ ≤ W := Wcap bound.2.2.2.2.1
  have logH : Real.log H ≤ W :=
    (show Real.log H ≤ _ by linarith only [charge,hA,Real.log_nonneg hr]).trans coefficientCost
  have Hprice : H ≤ Real.exp U := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp (logH.trans WU)
  have priceR : max Ucost (Real.log r) ≤ U :=
    max_le (prefCost.trans WU)
      ((show Real.log r ≤ _ by linarith only [charge,hA,Real.log_nonneg hH]).trans (coefficientCost.trans WU))
  have priceA : max Ugrad (1+A) ≤ U := max_le ((hAU.trans prefCost).trans WU) (by
    have h := (show A ≤ _ by linarith only [charge,Real.log_nonneg hH,Real.log_nonneg hr]).trans coefficientCost
    unfold U
    exact (show 1+A ≤ Ξ by unfold W Ξ at *; linarith only [h,wpos]).trans ξU)
  have hMap : Cm*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ≤ W :=
    (mul_le_mul_of_nonneg_left Λcap hCm.le).trans (by rw [← mul_assoc]; exact Wcap bound.2.2.2.2.2.1)
  obtain ⟨regular,init,smooth,flowJac,flowSecond,_,_,labelNorm,label,phase⟩ :=
    maps hμ hR hNext window center same coeff W hMap
  have hTcost : T ≤ Real.exp U := by
    have htime : T ≤ Real.exp (z^2) := by
      have ht : T ≤ 1/μ := window.2.2.2.2.2.1.le.trans ((le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using slow))
      rw [one_div] at ht
      apply (ht.trans mach).trans
      exact Real.exp_le_exp.mpr ((div_le_self (Real.rpow_nonneg hz₀ _) (by norm_num)).trans (by
        simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (3:ℝ)/2 ≤ 2)))
    exact htime.trans ((by simpa only [one_mul] using expCap ((by norm_num : (1:ℝ) ≤ 8).trans bound.1) : Real.exp (z^2) ≤ E).trans eU)
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  obtain ⟨_,_,smoothA,_,_,_,orthogonal,_,_,_⟩ := center.profile_particles.literal_second_packet_amplitude hμ window hu geom
  have aCap (w : SpaceTime) (hw : w ∈ S) : ‖fderivWithin ℝ a S w‖ ≤ E :=
    (P.closed_leading_amplitude_derivative_le_exp_of_commonCost hT (one_le_two.trans h₂) hℓ hℓ₁
      amplitude (hUA.trans hAU) hAU peakPrice common smoothA ⟨w.1,hw.1⟩ w.2).trans
      ((Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCost slow₀)).trans
        (expCap bound.2.2.2.2.2.2.2.2.1))
  have phaseCap (w : SpaceTime) (hw : w ∈ S) :
      DifferentiableAt ℝ coeff.C w ∧ DifferentiableAt ℝ coeff.V w ∧
      ‖fderiv ℝ coeff.C w‖ ≤ E ∧ ‖fderivWithin ℝ φ S w‖ ≤ E := by
    obtain ⟨hc,hv,cBound,phaseBound⟩ := derivatives hμ hR hNext window center same coeff w hw
    have cPrice : Real.exp (Cd*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ))) ≤ E :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Λcap hCd.le)).trans
        (by rw [← mul_assoc]; exact expCap bound.2.2.2.2.2.2.1)
    exact ⟨hc,hv,cBound.trans cPrice,phaseBound.trans cPrice⟩
  have inclusive {w : SpaceTime} (hw : w ∈ Ioo 0 T ×ˢ (univ : Set Space)) : w ∈ S :=
    ⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have near {w : SpaceTime} (hw : w ∈ Ioo 0 T ×ˢ (univ : Set Space)) : S ∈ 𝓝 w :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) (fun _ h => inclusive h)
  have hGrad : EqOn normal (spatialGradient φ) (Ioo 0 T ×ˢ (univ : Set Space)) := by
    intro w hw
    have read : HasGradientAt (fun y => φ (w.1,y)) (normal w) w.2 :=
      hasGradientAt_iff_hasFDerivAt.mpr (phaseDer ⟨w.1,(inclusive hw).1⟩ w.2)
    rw [spatialGradient_slice ((phaseSmooth.contDiffAt (near hw)).differentiableAt (by simp)),read.gradient]
  have jOld (w : SpaceTime) (hw : w ∈ Ioo 0 T ×ˢ (univ : Set Space)) : ‖velocityJacobian coeff.V w‖ ≤ Jold := by
    have read := grad ⟨w.1,(inclusive hw).1⟩ w.2
    have actual := mul_le_mul_of_nonneg_left read hμ.le
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),← mul_assoc,mul_inv_cancel₀ hμ.ne',one_mul] at actual
    change ‖fderiv ℝ (fun y => coeff.V (w.1,y)) w.2‖ ≤ Jold
    rw [eq_spatial_slice_of_eqOn coeff.velocity_agree (inclusive hw).1]
    exact actual
  have wave (w : SpaceTime) (hw : w ∈ Ioo 0 T ×ˢ (univ : Set Space)) :
      ‖fderiv ℝ a w‖ ≤ E ∧ ‖fderiv ℝ φ w‖ ≤ E ∧
      |deriv (Angle.profile ℓ) (freq*φ w)| *‖a w‖*‖fderiv ℝ φ w‖ ≤ Pfast := by
    have h : |deriv (Angle.profile ℓ) (freq*φ w)| *‖a w‖*‖fderivWithin ℝ φ S w‖ ≤ Pfast := fastAmp _ w (inclusive hw)
    rw [fderivWithin_of_mem_nhds (near hw)] at h
    exact ⟨by simpa only [fderivWithin_of_mem_nhds (near hw)] using aCap w (inclusive hw),
      by simpa only [fderivWithin_of_mem_nhds (near hw)] using (phaseCap w (inclusive hw)).2.2.2,h⟩
  have hUcost : 1 ≤ Ucost := hUA.trans hAU
  have readJets := jets hμ hR hNext window center same coeff P a second hUcost hAU common peakPrice amplitude
  have secondJetPay : Real.exp (Cj*Ucost) ≤ E :=
    (Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCost j₀)).trans
      (expCap bound.2.2.2.2.2.2.2.2.2.1)
  have parentJetPay : Real.exp (Cj*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ))) ≤ E :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Λcap j₀)).trans
      (by rw [← mul_assoc]; exact expCap bound.2.2.2.2.2.2.2.1)
  have j₂ (t : I) (x : Space) := readJets.1 t x
  have j₀' (t : I) (x : Space) := readJets.2.1 t x
  have jφ (t : I) (x : Space) (i : ℕ) (hi : 1 ≤ i) (h₂ : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ E^i :=
    (readJets.2.2 t x i hi h₂).trans (pow_le_pow_left₀ (Real.exp_nonneg _) parentJetPay _)
  have hAngle : Angle.period ≤ E := const Angle.period_pos.le bound.2.2.2.2.2.2.2.2.2.2
  have hSlopeCap : ℓ⁻¹ ≤ E := by
    unfold ℓ
    rw [← Real.exp_neg,show -(-8*z^2) = 8*z^2 by ring]
    exact expCap bound.1
  have slope (θ : ℝ) : |deriv (Angle.profile ℓ) θ| ≤ ℓ⁻¹ := by
    rw [Angle.deriv_profile hℓ hℓ₁]
    exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans (Angle.slope_bounds hℓ hℓ₁ θ).1,
      (Angle.slope_bounds hℓ hℓ₁ θ).2⟩
  let e : ℝ := 1/64
  let Lphys := closedFlowJacobianSup T Φ
  let Jl := Real.toNNReal E
  have meanCost : Rmean ≤ Real.exp U := meanRadius.trans ((expCap bound.2.2.2.1).trans eU)
  have radiusCost : 2*((ℓ/2)*Lphys) ≤ Real.exp U := by
    have raw : (2:ℝ)*((ℓ/2)*Lphys) ≤ Lphys := by
      calc
        _ = ℓ*Lphys := by ring
        _ ≤ _ := mul_le_of_le_one_left (zero_le_one.trans L₁) hℓ₁
    exact raw.trans (Lcost.trans ((by
      simpa only [one_mul] using expCap ((by norm_num : (1:ℝ) ≤ 8).trans bound.1) : Real.exp (z^2) ≤ E).trans eU))
  have baseState (w : SpaceTime) (hw : w ∈ S) :
      (1/2:ℝ)+2*e ≤ coeff.C w ∧ coeff.C w ≤ 2-2*e ∧ ‖coeff.V w‖+2*(1+(1/2:ℝ))*e ≤ (1/2:ℝ)*coeff.C w := by
    simpa only [coeff.sound_eq hw,coeff.velocity_agree hw,Function.uncurry_def] using center.2.2.2.2.1 w hw
  have positive : 0 < e := by norm_num [e]
  have chargeJ : (Jl:ℝ) ≤ Real.exp U := by unfold Jl; rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]; exact eU
  have labelCost : ‖innerSL ℝ m₀‖ ≤ Real.exp U := labelNorm.le.trans (oneE.trans eU)
  have slowCost : Angle.period*E ≤ Real.exp U :=
    (mul_le_mul_of_nonneg_right hAngle (Real.exp_nonneg _)).trans eProduct
  have hTimeCoefficients (w : SpaceTime) (hw : w ∈ S) :
      DifferentiableAt ℝ coeff.C w ∧ DifferentiableAt ℝ coeff.V w ∧ ‖fderiv ℝ coeff.C w‖ ≤ E :=
    ⟨(phaseCap w hw).1,(phaseCap w hw).2.1,(phaseCap w hw).2.2.1⟩
  have hMove (t : I) y : ‖X (t,y)‖ ≤ Lphys*‖y‖ := by
    simpa only [X,same t.property,Lphys] using center.norm_next_particle_le_closed_sup t y
  have profileParity (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (w : SpaceTime × ℝ) (hw : w ∈ S ×ˢ (univ : Set ℝ)) :
      P'.mean i (soundSpaceReflect w.1)+P'.oscillation i (soundProfileInputReflect w) =
        soundStateReflect (P'.mean i w.1+P'.oscillation i w) := by
    simpa only [qMean,qOsc] using reflectProfiles i hi w hw
  have second' : ∀ w ∈ S, ∀ β, (P'.oscillation 2 (w,β)).snd =
      (2*⟪normal w,velocityJacobian coeff.V w (a w)⟫_ℝ/(coeff.C w*‖normal w‖^2))*
        normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β := by
    rintro ⟨t,x⟩ hw β
    rw [qOsc]
    exact second ⟨t,hw.1⟩ x β
  have nonH := zero_le_one.trans hH
  have big : (64:ℝ) ≤ Real.exp Ξ := eInv.trans eCs
  have two : (2:ℝ) ≤ Real.exp Ξ := (by norm_num : (2:ℝ) ≤ 64).trans big
  have FourierWeight :
      1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (1*Ξ) := by
    rw [one_mul]
    exact weight.trans eCs
  have νInv : ((1:ℝ)-(1/2))⁻¹ ≤ Real.exp (1*Ξ) := by norm_num at ⊢; exact two
  have rtInv : (1+(4*((5:ℝ)/4)-1)⁻¹) ≤ Real.exp U := by norm_num at ⊢; exact ((by norm_num : (5:ℝ)/4 ≤ 2).trans twoE).trans eU
  have U₀ : 0 ≤ U := (zero_le_one.trans hΞ).trans ξU
  have weightInv : 1+((5:ℝ)/4-1)⁻¹ ≤ Real.exp U := by
    have h := (const (by norm_num : (0:ℝ) ≤ 5) ((by norm_num : (5:ℝ) ≤ 8).trans bound.1)).trans eU
    norm_num
    exact h
  let solveNow := solve (T := T) (freq := freq) (P₀ := P₀) (ε := ε) (η := η) (Rprev := Rold)
    hT (by norm_num : 1 < (5:ℝ)/4) (by norm_num) Ψ P'
    (fun w => -⟪normal w,coeff.V w⟫_ℝ) (fun _ => H) (fun _ => H) (fun _ => H) (fun _ => H)
    (Peak := Peak) (e := e) (Kparent := Kparent) (Klead := Klead) (Ξ := Ξ) (ΞA := Ξ) (cost := Ucost)
    (Kc := E) (ℓ := ℓ) (Lphys := Lphys) (Dₐ := E) (Dphase := E) (F := Angle.period) (F₁ := ℓ⁻¹)
    (Jold := Jold) (Pfast := Pfast) (Dgraph := E) (B₀ := E) (B₁ := E) (B₂ := E)
    (S₀ := E) (S₁ := E) (S₂ := E)
    Jl Jl (innerSL ℝ m₀) B
  obtain ⟨_,_,_,hf,Rcorr,hRadius,oldCorr,meanCorr,timeCorr,_upper,childResult⟩ :=
    solveNow hR positive hε (by norm_num at ⊢; exact hP₀) hP₀ (by norm_num at ⊢; exact hP₀) velocityLow
    hΞ le_rfl freqPos freqPay ampNonneg amplitude peakAfford (price'.mono priceR priceA)
    (zero_le_one.trans L₁) radPos (Real.exp_nonneg _) (Real.exp_nonneg _) Angle.period_pos.le hJold hPfast
    ⟨Real.exp_nonneg _,eU⟩ ⟨Real.exp_nonneg _,eU⟩ ⟨Real.exp_nonneg _,eU⟩ ⟨Real.exp_nonneg _,eU⟩
    (hAngle.trans eU) ⟨inv_nonneg.mpr hℓ.le,hSlopeCap.trans eU⟩
    ⟨Real.exp_nonneg _,eU⟩ ⟨Real.exp_nonneg _,eU⟩ ⟨Real.exp_nonneg _,eU⟩
    ⟨hKparent,hKlead,parentTime,leadTime⟩
    ⟨smallε,εPower,hη,hη₈,hκη,hP₀,timeLow,solverLow,invLow,ηLow,massLow⟩ ⟨oldLow,meanLow⟩
    ⟨by norm_num at ⊢; exact two,by norm_num [e] at ⊢; exact big,by rw [one_mul]; exact outside.trans eCs⟩
    ⟨by rw [one_mul]; exact timeInv.trans eCs,by rw [one_mul]; exact εInv.trans eCs,νInv,FourierWeight⟩
    (by rw [one_mul]; exact ηlog.trans (Wcap bound.2.1 |>.trans wξ))
    (by rw [one_mul]; exact prefCost.trans wξ)
    (fun _ _ => ⟨Hprice,Hprice⟩) (fun _ _ => Hprice) (fun _ _ => Hprice) ⟨hTcost,labelCost,chargeJ,chargeJ⟩
    oldSmooth phaseSmooth normalSmooth timeSmooth
    ⟨hGrad,phaseDer,timeDer,exactResidual,fun _ => nonH,fun _ => nonH,fun _ _ => nonH,fun _ _ => nonH⟩
    ⟨oldWord,normalWord,normalJet,timeJet,parentJet,reflectOld,reflectPhase,profileParity⟩
    baseState regular init smooth smoothA (Angle.profile_smooth hℓ hℓ₁)
    ⟨flowJac,fun t x => (flowSecond t x).1,label,fun t x => (orthogonal _ ⟨t.property,mem_univ x⟩).2⟩
    (fun w hw => (orthogonal w hw).1) hTimeCoefficients jOld wave
    (Angle.profile_periodic hℓ hℓ₁) (Angle.averageOf_profile_eq_zero hℓ hℓ₁) (Angle.profile_abs_le hℓ hℓ₁) slope
    second' (fun t x => ⟨(j₂ t x).1.trans secondJetPay,(j₂ t x).2.1.trans secondJetPay,(j₂ t x).2.2.trans secondJetPay⟩)
    jφ (fun t x => ⟨(j₀' t x).1.trans parentJetPay,(j₀' t x).2.1.trans parentJetPay,(j₀' t x).2.2.trans parentJetPay⟩)
    (fun t x q => ((hCurv t x).2.2 q).1) (fun t x q => ((hCurv t x).2.2 q).2)
    Subset.rfl hMove meas anti B₀ parentEnvelope parentMoment fastMoment
    ⟨slowCost,pairE,by norm_num at ⊢; exact twoE.trans eU,by norm_num at ⊢; exact U₀,eU,hTcost,
      radiusCost,meanCost,weightInv,rtInv⟩
    (by rw [one_mul]; exact εlog.trans ((Wcap bound.2.1).trans wξ))
  exact ⟨hf,Rcorr,hRadius,oldCorr,meanCorr,timeCorr,_upper.trans outside,by simpa only [V,Z,qMean,qOsc] using childResult⟩

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
theorem exists_second_packet_exact_correction_on_prescribed_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax η : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hη : 0 < η) (hη₈ : η < 1/8) (hκη : κ₀ ≤ η)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let εsolver := secondPacketNewtonRadialTolerance basis hi hk₀ hQmax bLin bStar hLin
    ∃ Csolver : ℝ, 0 < Csolver ∧
    ∀ q : ℕ,
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∀ {N : ℕ}, Nmin ≤ N → ∀ (degree : ℕ) {Cmajor Ecap Er ε : ℝ},
      1 ≤ Cmajor → 0 ≤ Ecap → 0 ≤ Er → 0 < ε → ε ≤ εsolver → ε^(4/3:ℝ) ≤ Qmax →
    ∃ Rexp : ℝ, 1 ≤ Rexp ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad δ absoluteParent timeBudget : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst J (Function.uncurry old₀.flow.v)}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      1 ≤ Rmean → Rold ≤ Real.exp (Er*z^2) → Rmean ≤ Real.exp (Er*z^2) →
      μ*child.target = outerSlowWidth z 0 → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      ExactPhysicalPacketCurvature (Sslow/μ) absoluteParent timeBudget child.flow → timeBudget ≤ 1-4*η →
      SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow → 7*δ ≤ ε/2 →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
      1 ≤ Ugrad → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      (∀ w ∈ S, old (soundSpaceReflect w) = soundStateReflect (old w)) →
      (∀ w ∈ S, φ (soundSpaceReflect w) = -φ w) →
      (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ S ×ˢ (univ : Set ℝ),
        P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
          soundStateReflect (P.mean i w.1+P.oscillation i w)) →
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
          (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) →
      let freq := outerLayerFrequency z 1
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      ∃ (hf : 1 ≤ freq) (Rcorr : ℝ) (hRadius : 1 ≤ Rcorr),
        Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*z^2) ∧
        PreparedPacketCompleteChildOnGraph (d := 1/2) (D := 2) (ν := 1/2) (Cinv := Cinv)
          (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
          (1+Real.log freq) dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4)
          hRadius q bLin b N hLin hb Z := by
  intro d₀ k₀ dLow εsolver
  obtain ⟨Csolver,hCsolver,pick⟩ := exists_positive_packet_exact_correction_on_prescribed_prefix
    basis hi hk₀ hQmax hη hη₈ hκη bLin bStar hLin Cflow Cnext CH hFlow hNext (64*Real.exp 6+3) (by positivity)
  refine ⟨Csolver,hCsolver,?_⟩
  intro q b hb
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,choose⟩ := pick q
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,?_⟩
  intro N hN degree Cmajor Ecap Er ε hMajor hEcap hEr hε smallε εPower
  obtain ⟨Rexp,hRexp,use⟩ := choose hN degree hMajor hEcap hEr hε smallε εPower
  refine ⟨Rexp,hRexp,?_⟩
  filter_upwards [use] with z solve
  intro μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad δ absoluteParent timeBudget
    old₀ child ray Φ Ψ hμ hμ₁ mach slow hR oldRadius meanRadius target flowCost window center grad physical timeBudgetLe
    parentRadial hδ T hT I S ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu D F F₁ Z₀ Z₁ geom d history early peak a leading Peak old amp P
  have clock : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  exact solve hμ hμ₁ mach clock hR oldRadius meanRadius target.ge flowCost window center
    (grad.on_closed_packet_slices hμ window) physical timeBudgetLe parentRadial hδ same coeff hu geom history early peak P

end ChaplyginBlowup.Seed
