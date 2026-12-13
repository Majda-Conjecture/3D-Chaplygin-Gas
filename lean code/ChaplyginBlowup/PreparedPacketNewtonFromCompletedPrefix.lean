import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphs
import ChaplyginBlowup.PreparedPacketNewtonNeighborhoodGeneral
import ChaplyginBlowup.PreparedPacketTrialCurvatureFromActualResidual
import ChaplyginBlowup.SoundProfilePreparedClosedFlowAtGate
import ChaplyginBlowup.PreparedPacketParentFlowLipschitz
import ChaplyginBlowup.SoundProfilePreparedStateMargin
import ChaplyginBlowup.SoundProfileClosedStateDistances
import ChaplyginBlowup.SoundProfileFiniteReflection
import ChaplyginBlowup.OuterPreparedSeedWeightedGraph
import ChaplyginBlowup.PreparedPacketTrialStateFromPrefix

/-! Build the Newton trial for the actual finite phase sum in Proposition 5.6.
The closed representative, source, particle flow, parity and trial all come
from one completed prefix at the selected correction radius. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 14000000 in
set_option linter.unusedVariables false in
/-- The physical trial at the selected radius, with the same finite sum,
normalized source and weighted graph. -/
@[irreducible] def PreparedPacketTrialAtRadius
    {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver : ℝ}
    (G Y dLow Bphys γ : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) : Prop :=
    ∀ {N : ℕ} (hN : 6 ≤ N) (Φ : ℝ → Space ≃ₜ Space)
      {normal ampDir v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
      {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N (fun z => Φ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ)
      {Peak e Yq Jcap W remainder Kparent Klead : ℝ}
      (Jl J₂ : ℝ≥0) (l : Space →L[ℝ] ℝ),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let old (z : SpaceTime) : SoundState := (v₀ z,c₀ z)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
      (profileSoundFibre A) j t m
    let A₀ := max P.A 33
    let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*B 0
    let Ctime := ∑ j ∈ Finset.range 3, Hψ j
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r Dφ b
    let Cmass := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖(fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(4*(HC*weight 2 P.A P.r))
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, wt i j
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    ((0 < Rmean) ∧
      (0 ≤ Peak) ∧
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) ∧
      (L ≤ freq) ∧
      (Ader ≤ G) ∧
      (ContDiffOn ℝ ∞ old S) ∧
      (ContDiffOn ℝ ∞ φ S) ∧
      (ContDiffOn ℝ ∞ normal S) ∧
      (ContDiffOn ℝ ∞ ψ S)) →
    ((EqOn normal (spatialGradient φ) Si) ∧
      (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) ∧
      (EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S) ∧
      (EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ j, 0 ≤ Hψ j) ∧
      (∀ j ≤ 2, 0 ≤ C j) ∧
      (∀ j ≤ 3, 0 ≤ Hparent j)) →
    ((∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) ∧
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
        B j*weight (m+j) P.A P.r) ∧
      (ProfileTotalJetBound T normal 2 0 P.A P.r B) ∧
      (ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ) ∧
      (ClosedProfileCylinderBounds T a Rmean P.A P.r 3 (fun _ => 1)
      ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent) ∧
      (∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) ∧
      (∀ z ∈ S, φ (soundSpaceReflect z) = -φ z) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
        soundStateReflect (P.mean i z.1+P.oscillation i z))) →
    ((0 < e) ∧
      (e⁻¹ ≤ Y) ∧
      (∀ z ∈ S, d+2*e ≤ c₀ z ∧ c₀ z ≤ D-2*e ∧ ‖v₀ z‖+2*(1+ν)*e ≤ ν*c₀ z) ∧
      ((N:ℝ)*Bflow*freq⁻¹ ≤ e) ∧
      (∀ z ∈ S, ‖(Z z).fst‖+1 ≤ P₀) ∧
      (ClosedSlabFlowRegularity T X v₀) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space))) →
    ((∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ Jl ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ Jl) ∧
      (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (Φ t : Space → Space) x‖ ≤ J₂) ∧
      (∀ (t : I) y, φ (t,X (t,y)) = l y) ∧
      (∀ (t : I) x, ⟪normal (t,x),ampDir (t,x)⟫ = 0) ∧
      (1 ≤ W) ∧
      (T ≤ Real.exp W) ∧
      (‖l‖ ≤ Real.exp W) ∧
      ((Jl:ℝ) ≤ Real.exp W) ∧
      (((Jl^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W) ∧
      ((Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W) ∧
      (2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W) ∧
      (11*W ≤ Real.log freq)) →
    ((1 ≤ Yq) ∧
      (Yq^4 = freq) ∧
      (12/freq ≤ η) ∧
      (8/Yq ≤ η) ∧
      (0 ≤ Jcap) ∧
      (Jcap+1 ≤ P₀) ∧
      (Jcap ≤ Yq) ∧
      (0 ≤ remainder) ∧
      (remainder ≤ Yq)) →
    ((0 ≤ Kparent) ∧
      (0 ≤ Klead) ∧
      (Kparent*T^2/Real.pi^2 ≤ 1-4*η) ∧
      (Klead*T^2/Real.pi^2 ≤ η/2) ∧
      (T ≤ Yq) ∧
      (d⁻¹ ≤ Yq) ∧
      (Dφ ≤ Yq) ∧
      (Cmass ≤ Yq) ∧
      (Cmom ≤ Yq)) →
    ((∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ Dφ) ∧
      (∀ (v : SpaceTime → Space), ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) S →
      ∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ Jcap) ∧
      (∀ (c : SpaceTime → ℝ), ContDiff ℝ 2 c → EqOn c (Prod.snd ∘ Z) S →
      ∀ (t : I) (x q : Space),
        ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (c z)⁻¹))) (t,x) q,q⟫ ≤
          (Kparent+Klead+remainder*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2) ∧
      (∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      EqOn (fun z => (v z,c z)) Z S →
      ∃ envelope : ℝ → ℝ, Measurable envelope ∧ AntitoneOn envelope (Ioi 0) ∧ (∀ r, 0 ≤ envelope r) ∧
        (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ envelope ‖x‖) ∧
        eLpNorm envelope 1 (volume.restrict (Ioi 0))+
          (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm envelope 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4))) →
    let p := zero_lt_one.trans_le hf
    let baseTrace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
    let Bop := weightedSoundBilinear hT.le p (zero_le_one.trans ha.le) (zero_lt_one.trans_le hR) b
      ((show 2 ≤ 5+8 by decide).trans ((Nat.add_le_add_right hLin 8).trans hb))
    ∃ (base : ScaledSoundCorrectionSpace hT.le p b) (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) Z S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ t : I, (baseTrace base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a Rcorr x • soundPerturbation v c (t,x)) ∧
      baseTrace base = soundTraceReflection T (baseTrace base) ∧
      carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
        carlemanOrderNorm G freq readout (angularFourierFactor • (Aop base+Bop base base)) ≤
          ENNReal.ofReal (Real.exp (2*G)) ∧
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε Csolver dLow Bphys G a Rcorr γ bLin b base

set_option synthInstance.maxHeartbeats 1000000 in
private abbrev PreparedPacketRadiusRealizer
    {T freq a P₀ ε η R d D ν Cinv κ₀ Qmax C : ℝ}
    (G Y dLow Bphys γ : ℝ) (hT : 0 < T) (hf : 1 ≤ freq) (bLin b : ℕ) : Prop :=
    ∀ {K e M Q F Bflow : ℝ}, 0 ≤ K → 0 < e → 0 ≤ Q → 1 ≤ F → 0 ≤ Bflow →
      K ≤ Y → e⁻¹ ≤ Y → F ≤ Y → Bflow ≤ Y →
      T*M ≤ η → Q*T^2/Real.pi^2 ≤ 1-3*η →
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
      (∀ q, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+q),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b q) u = base) →
      ‖base‖ ≤ Y →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        d+e ≤ c z ∧ c z ≤ D-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z ∧
          ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
          ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K) →
      (∀ (t : I) x, ‖v (t,x)‖+1 ≤ P₀ ∧ ‖velocityJacobian v (t,x)‖+1 ≤ P₀ ∧
        |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)|+1 ≤ P₀) →
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M →
      (∀ᵐ z ∂slabVolume T, ∀ q : Space,
        ⟪effectiveJacobiCurvature (fun y => (c y)⁻¹) v z q,q⟫ ≤ Q*‖q‖^2) →
    ∀ (radialBound : ℝ → ℝ), Measurable radialBound → AntitoneOn radialBound (Ioi 0) → (∀ r, 0 ≤ radialBound r) →
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ radialBound ‖x‖) →
      (let σ := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm radialBound 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm radialBound 4 σ ≤ ENNReal.ofReal (3*ε/4)) →
      PreparedPacketClosedFlow T v F Bflow →
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20600000 in
private theorem preparedPacket_trial_at_selected_radius
    {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver dLow Bphys γ : ℝ}
    {bLin b : ℕ} (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ Rcorr) (hRmeanCorr : Rmean ≤ Rcorr)
    (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) (hd : 0 < d) (hν : 0 ≤ ν)
    (hP₀ : 2 ≤ P₀) (hdcap : d⁻¹ ≤ P₀) (hDcap : D ≤ P₀) (hη : 0 < η) (hη₈ : η < 1/8) :
    let B₀ := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
    let Btrial := B₀+5
    let G := 1+Real.log freq
    let Y := Real.exp (Btrial*G)
    PreparedPacketRadiusRealizer (P₀ := P₀) (a := a) (ε := ε) (η := η) (R := Rcorr)
      (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (C := Csolver)
      G Y dLow Bphys γ hT hf bLin b →
    PreparedPacketTrialAtRadius (P₀ := P₀) (a := a) (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr)
      (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver)
      G Y dLow Bphys γ hT hf ha hR bLin b hLin hb := by
  intros B₀ Btrial G Y trial
  have hB₀ : 0 ≤ B₀ := add_nonneg (by norm_num) (Real.log_nonneg (le_max_left _ _))
  have hBtrial : 1 ≤ Btrial := by dsimp only [Btrial]; linarith only [hB₀]
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hLog : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  unfold PreparedPacketTrialAtRadius
  intros N hN Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e Yq Jcap W
    remainder Kparent Klead Jl J₂ l I S Si Ω old X V Q Z J A₀ Ader toCov Dφ Ctime wt Sc Rc HC L
    Cmass Cmom Bword Bflow hProfile hEquations hArrays hStateData hFlowData hQuarterData hCurvatureData hPhysicalData
    p baseTrace lower readout Aop Bop
  rcases hProfile with ⟨hRmean,hPeak,hAmp,hGate,hExponent,hOld,hφ,hNormal,hψ⟩
  rcases hEquations with ⟨hGrad,hCov,hTime,hExact,hB,hHψ,hCnonneg,hParent⟩
  rcases hArrays with ⟨hOldJet,hNormalWord,hNormalJet,hψJet,hParentJet,hOldRef,hPhaseRef,hProfilesRef⟩
  rcases hStateData with ⟨he,hePay,hOldState,hClose,hSpeed,hFlow,hInit,hFaces⟩
  rcases hFlowData with ⟨hJac,hSecond,hPhase,hOrth,hW,hTW,hlW,hJlW,hJ₂W,hBflowW,hTail,hFlowGate⟩
  rcases hQuarterData with ⟨hYq,hScale,hMassGate,hTailGate,hJcap,hJsmall,hJpay,hRem,hRemPay⟩
  rcases hCurvatureData with ⟨hKparent,hKlead,hKparentPay,hKleadPay,hTpay,hdPay,hPhasePay,hCmass,hCmom⟩
  rcases hPhysicalData with ⟨hPhaseBound,hVelocity,hEnthalpy,hRadial⟩
  have hSix : 6 ≤ b := (show 6 ≤ 5+8 by decide).trans ((Nat.add_le_add_right hLin 8).trans hb)
  have hTwo : 2 ≤ N := (show 2 ≤ 6 by decide).trans hN
  have hGraph := @ClosedSoundProfilePrefix.exists_physicalNewtonGraphs_of_completedPrefix
    T a Rmean Rcorr Peak freq G N X normal K old φ amp (fun z : SpaceTime × ℝ => (f z.2 • ampDir z.1,0))
    P hT hTwo hf ha₀ ha' hRmean hR hRmeanCorr hPeak hAmp
    b hSix ψ C B Hparent Hψ hG hLog hGate hExponent hOld hφ hNormal hψ hGrad hCov hTime hExact hB hHψ
    hCnonneg hParent hOldJet hNormalWord hNormalJet hψJet hParentJet
  obtain ⟨_,states,sources,v,c,hTrace,_,_,hLifts,hBase,_,hCarleman,hv,hc,hAgree,hSmooth,⟨Pc⟩,⟨Pv⟩,
    hRep,hQ,hResidual,hDerivative,hLip⟩ := hGraph
  have hClosed := @ClosedSoundProfilePrefix.stateAndResidualClosedWords
    T a Rmean Peak freq N X normal K old φ amp (fun z : SpaceTime × ℝ => (f z.2 • ampDir z.1,0))
    P hT hTwo hf hPeak hAmp C B Hparent hOld hφ hNormal hGrad hExact
    (fun j hj => ⟨hCnonneg j hj,hB j⟩) hParent hOldJet hNormalWord hParentJet
  obtain ⟨_,hZ,_,hPeriod,_,_,hWords⟩ := hClosed
  have hStates := P.phaseGraph_trialState_from_parentMargins hT hf hTwo hPeak hAmp hd hν he.le hdcap hDcap c v
    hAgree hOldState hClose
  have hState (t : I) (x : Space) := hStates.1 (t,x) ⟨t.property,mem_univ x⟩
  have hSound : ∀ z ∈ S, d ≤ c z ∧ c z ∈ Icc P₀⁻¹ P₀ := hStates.2
  have hvRep : EqOn v (Prod.fst ∘ Z) S := fun _ hz => congrArg Prod.fst (hAgree hz)
  have hcRep : EqOn c (Prod.snd ∘ Z) S := fun _ hz => congrArg Prod.snd (hAgree hz)
  obtain ⟨_,hMassOne,hK,hMass,hMassTime,hIntegral,hSigned,hCurvature,_,_⟩ :=
    @preparedPacket_trialCurvature_of_normalizedResidual T freq Yq P₀ d η Dφ Rmean
      (HC*weight 1 P.A P.r) (HC*weight 2 P.A P.r) Jcap remainder Kparent Klead
      hT hf hYq hScale hP₀ hd hη hη₈ hMassGate hTailGate hJcap hRem hKparent hKlead hTpay hdPay hPhasePay
      hJpay hRemPay N hN c φ v Q hc hv Pc Pv hCmass hCmom hSound hφ hQ hResidual hPhaseBound hPeriod
      (fun t => by simpa only [Nat.zero_add] using (hWords t 0 (by decide) 0).2.2)
      (fun t => by simpa only [Nat.add_zero,one_add_one_eq_two] using (hWords t 0 (by decide) 1).2.2)
      (hVelocity v hv hvRep) (hEnthalpy c hc hcRep) hKparentPay hKleadPay
  let Kphys := preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖)
  have hKphys : 0 ≤ Kphys := by
    dsimp only [Kphys]
    have h := preparedPacketClosedGraphDerivativeConstant_pos.le
    positivity
  have hDec : Real.exp (B₀*G) ≤ Y := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : 0 ≤ (5:ℝ))) (zero_le_one.trans hG))
  have hFreqPay : freq ≤ Y := calc
    _ = Real.exp (Real.log freq) := (Real.exp_log (zero_lt_one.trans_le hf)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hLog.trans (le_mul_of_one_le_left (zero_le_one.trans hG) hBtrial))
  have hDerPay := preparedPacket_closedGraphDerivativeCap_le_exp hf hG hLog (hBase.trans hGate)
  have hLipPay : (Real.toNNReal Kphys : ℝ) ≤ Real.exp (B₀*G) := by
    rw [Real.coe_toNNReal _ hKphys]
    exact (le_max_right _ _).trans hDerPay
  have hPhysicalSpeed (t : I) (x : Space) : ‖v (t,x)‖+1 ≤ P₀ := by
    have hEq : v (t,x) = (Z (t,x)).fst := hvRep ⟨t.property,mem_univ x⟩
    rw [hEq]
    exact hSpeed (t,x) ⟨t.property,mem_univ x⟩
  have hFlowCaps (t : I) (x : Space) :
      ‖v (t,x)‖ ≤ Real.toNNReal (P₀-1) ∧ ‖velocityJacobian v (t,x)‖ ≤ Real.toNNReal Jcap := by
    rw [Real.coe_toNNReal _ (by linarith only [hP₀]),Real.coe_toNNReal _ hJcap]
    exact ⟨le_sub_iff_add_le.mpr (hPhysicalSpeed t x),hVelocity v hv hvRep t x⟩
  obtain ⟨hMap,hInvLip⟩ :=
    @ClosedSlabFlowRegularity.preparedPacket_parentFlow_lipschitz T v₀ Φ hFlow Jl J₂ hFaces hJac hSecond
  obtain ⟨F,hF,hFpay,hFlowPay,⟨hActualFlow⟩⟩ :=
    @ClosedSoundProfilePrefix.exists_preparedClosedFlow_at_profileFrequencyGate
      T a Rmean Peak freq W B₀ hT hf N hTwo Φ normal ampDir v₀ c₀ φ K amp f P hPeak hAmp l Jl (Jl^2*J₂)
      (Real.toNNReal (P₀-1)) (Real.toNNReal Jcap) (Real.toNNReal Kphys) v c hW hB₀
      hOld.fst.continuousOn hFlow hInit
      (fun t => (hFaces t).1.differentiable (by simp)) (fun t => (hFaces t).2.differentiable (by simp))
      hPhase hCov hOrth hMap (fun t x => (hJac t x).2) hInvLip hTW hlW hJlW hJ₂W hBflowW hTail hFlowGate
      hAgree hv Pv hFlowCaps (fun t => hLip t t.property) hLipPay
  obtain ⟨envelope,hMeas,hMono,hNonneg,hCover,hBudget⟩ := hRadial c v hc hv hAgree
  have hFiniteParity : ∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z) :=
    @ClosedSoundProfilePrefix.phaseGraph_reflect T a Rmean freq N X normal K old φ amp
      (fun z : SpaceTime × ℝ => (f z.2 • ampDir z.1,0)) P hOldRef hPhaseRef hProfilesRef
  have hRef : baseTrace (states 0) = soundTraceReflection T (baseTrace (states 0)) :=
    closed_weighted_trace_reflection_of_physical_parity hT a Rcorr Z (baseTrace (states 0)) hZ.continuousOn
      (hTrace 0) (fun z hz => hFiniteParity z ⟨Ico_subset_Icc_self hz.1,hz.2⟩)
  refine ⟨states 0,v,c,hv,hc,hAgree,⟨Pc⟩,⟨Pv⟩,hRep,hRef,hCarleman,?_⟩
  refine trial (K := max 1 Kphys) (e := e) (F := (F:ℝ)) (Bflow := T*(Real.toNNReal Kphys:ℝ)*(F:ℝ)^4)
    (zero_le_one.trans (le_max_left _ _)) he hK hF (by positivity)
    (hDerPay.trans hDec) hePay hFpay hFlowPay hMassTime hCurvature (states 0)
    (fun n => ⟨states n,(hLifts n).1⟩) (hBase.trans (hGate.trans hFreqPay)) c v hc hv Pc Pv
    (fun t => energyPairMap.contDiff.comp (((hSmooth t).2.sub contDiff_const).prodMk (hSmooth t).1))
    hRep ?_ ?_ hIntegral hSigned envelope hMeas hMono hNonneg hCover hBudget hActualFlow
  · intro t x
    obtain ⟨lo,up,sub⟩ := hState t x
    obtain ⟨hcD,hvD,hvD₂⟩ := hDerivative t x
    exact ⟨lo,up,sub,hcD.trans (le_max_right _ _),hvD.trans (le_max_right _ _),
      hvD₂.trans (le_max_right _ _),(hMass t x).trans (hMassOne.trans (le_max_left _ _))⟩
  · intro t x
    have hVel := add_le_add (hVelocity v hv hvRep t x) (le_refl (1:ℝ))
    have hMassCap := add_le_add ((hMass t x).trans hMassOne) (le_refl (1:ℝ))
    exact ⟨hPhysicalSpeed t x,hVel.trans hJsmall,
      hMassCap.trans (by simpa only [one_add_one_eq_two] using hP₀)⟩


set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem exists_preparedPacket_trial_of_completedPrefix
    {Cinv κ₀ Qmax d D ν : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (hd : 0 < d) (hD : 0 ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let B₀ := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
    let Btrial := B₀+5
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq a P₀ ε Csolver η Rprev Rmean : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
    let G := 1+Real.log freq
    let Y := Real.exp (Btrial*G)
    (ha : 1 < a) → a ≤ (3:ℝ)/2 →
    0 < ε → 0 ≤ Csolver → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    2 ≤ P₀ → T ≤ P₀ → d⁻¹ ≤ P₀ → D ≤ P₀ → Csolver ≤ P₀ →
    Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y → (1-ν)⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ (Rcorr : ℝ) (hR : 1 ≤ Rcorr), Rprev ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ P₀^276 ∧
    PreparedPacketTrialAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀) (ε := ε) (η := η)
      (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀)
      (Qmax := Qmax) (Csolver := Csolver) G Y dLow Bphys γ hT hf ha hR bLin b hLin hb := by
  intros B₀ Btrial d₀ k₀ dLow
  have hB₀ : 0 ≤ B₀ := add_nonneg (by norm_num) (Real.log_nonneg (le_max_left _ _))
  have hBtrial : 1 ≤ Btrial := by dsimp only [Btrial]; linarith only [hB₀]
  obtain ⟨Bphys,γ,hBphys,hγ,select⟩ :=
    exists_preparedPacket_trialNeighborhood_with_sound_bounds hBtrial hi hk₀ hd hD hν hν₁ bLin b hLin hb
  refine ⟨Bphys,γ,hBphys,hγ,?_⟩
  intros T freq a P₀ ε Csolver η Rprev Rmean hT hf G Y ha ha' hε hC hQmax hη hη₈ hκ hP₀ hTcap
    hdcap hDcap hCcap hIcap hηcap hMasscap hPrev hMean hPrice hInvT hInvε hInvν hWeight
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hLog : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  obtain ⟨Rcorr,hRadius,hRhi,trial⟩ := @select T freq G a P₀ ε Csolver η Rprev Rmean hT hf hG hLog ha ha' hε hC hQmax hη hη₈ hκ
    hP₀ hTcap hdcap hDcap hCcap hIcap hηcap hMasscap hPrev hMean hPrice hInvT hInvε hInvν hWeight
  have hR : 1 ≤ Rcorr := (le_max_right T 1).trans ((le_max_right _ _).trans hRadius)
  have hRprevCorr : Rprev ≤ Rcorr := (le_max_left Rprev Rmean).trans ((le_max_left _ _).trans hRadius)
  have hRmeanCorr : Rmean ≤ Rcorr := (le_max_right Rprev Rmean).trans ((le_max_left _ _).trans hRadius)
  refine ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,(le_max_left T 1).trans ((le_max_right _ _).trans hRadius),hRhi,?_⟩
  exact preparedPacket_trial_at_selected_radius hT hf ha ha' hR hRmeanCorr
    hLin hb hd hν hP₀ hdcap hDcap hη hη₈ trial

end ChaplyginBlowup.Acoustic
