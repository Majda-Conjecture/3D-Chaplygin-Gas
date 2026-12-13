import ChaplyginBlowup.SoundProfileActualFiniteStep
import ChaplyginBlowup.SoundProfileFinitePrefixAdvance

/-! Advance the actual same-background mean, transverse and longitudinal
profile at one level in the pinned manuscript. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz EulerLinearDuhamel

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 120000000 in
/-- One actual update, preserving all size receipts and the same second sound at every retained level. -/
theorem exists_actualSoundProfilePrefixAdvanceFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce Csound Cgraph Cmix Cslow Ctransport Cforce : ℝ) (dHigh : ℕ),
    0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧ 0 < Csound ∧
    0 < Cgraph ∧ 0 < Cmix ∧ 0 < Cslow ∧ 0 < Ctransport ∧ 0 < Cforce ∧
      ∀ {T κeff : ℝ} (hT : 0 < T), κ₀ ≤ κeff →
        ∀ (c : ℝ → Space → ℝ) (v : ℝ → Space → Space) (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        ∀ (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U → SoundEquations v c T →
        ∀ (_soundPath : ClosedBackgroundSobolevPath hT c' 1)
          (_velocityPath : ClosedBackgroundSobolevPath hT v' 0),
        Measurable c' → Measurable v' →
        ∀ {cExt : ℝ}, 0 < cExt → (∀ t x, cExt ≤ c t x) →
        ∀ {CExt VExt KcExt KvExt : ℝ≥0}, (∀ t x, |c t x| ≤ CExt) → (∀ t x, ‖v t x‖ ≤ VExt) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ KcExt) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ KvExt) →
        (∀ t ∈ I, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → S ⊆ O → S ⊆ U →
        ContDiffOn ℝ ∞ c' S → ContDiffOn ℝ ∞ v' S →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y S → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x, X (0,x) = x) →
        (∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : I, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t : I, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖ ≤ B ‖z.2‖) →
        let r₀ := volume.restrict (Ioi (0:ℝ))
        eLpNorm B 1 r₀+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r₀ ≤ ENNReal.ofReal ε →
        0 ≤ 2*Real.log (Real.pi*Cinv) →
        ∀ {Plo Pwt aWt R : ℝ}, 2 ≤ Plo → 2 ≤ Pwt → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → Pwt^45 ≤ R →
        T ≤ Pwt → d⁻¹ ≤ Pwt → D ≤ Pwt → C ≤ Pwt → Cinv ≤ Pwt → κeff⁻¹ ≤ Pwt → massEstimateConstant ≤ Pwt →
        (∀ᵐ z ∂slabVolume T, ‖v' z‖ ≤ Pwt) → (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v' z‖ ≤ Pwt) →
        let Kv := lpNorm (velocityJacobian v') ⊤ (slabVolume T)
        1+T+T⁻¹ ≤ Plo^a₀ → D ≤ Plo^a₀ → d⁻¹ ≤ Plo^a₀ → κeff⁻¹ ≤ Plo^a₀ →
        Kv ≤ Plo^a₀ → C ≤ Plo^a₀ → massEstimateConstant ≤ Plo^a₀ → 2*Kv ≤ Plo^a₀ → T/Real.pi ≤ Plo^a₀ →
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) → T*(eLpNorm B 4 r₀).toReal^(4/3:ℝ) ≤ Qmax →
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ 2*Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v' (t,X (t,x))) I (t:ℝ)) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^a₀ →
        (∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤ volume ≤ ENNReal.ofReal Kflow) →
        (∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤ volume ≤ ENNReal.ofReal Kflow) →
        κeff ≤ 1-k*T^2/Real.pi^2 →
        ∀ {A r H Bc Peak : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ H → 0 ≤ Bc → 0 ≤ Peak →
        ∀ (normal : SpaceTime → Space) (Bphase : ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (g : Trace T ℝ) (Hv Hb Hc Hi Cz : ℕ → ℝ)
        (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (f fθ : SpaceTime × ℝ → ℝ)
        {N : ℕ} (_ : 2 ≤ N) {dSound : ℝ} (_ : 0 < dSound),
        let Ω₀ := Si ×ˢ (univ : Set ℝ)
        let direction := transverseLabelAngleAxis
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let leading (z : SpaceTime × ℝ) : SoundState := (f z • a₁ z.1,0)
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        let Ω := S ×ˢ (univ : Set ℝ)
        let parity (n : ℕ) (P : ClosedSoundProfilePrefix T aWt R N n X normal K old φ amp leading) :=
          ∀ i ∈ Finset.Icc 1 n, ∀ w ∈ Ω,
            P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
              soundStateReflect (P.mean i w.1+P.oscillation i w)
        let reflectBackground :=
          (∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) ∧
          (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) ∧
          (∀ (t : I) y, X (t,-y) = -X (t,y)) ∧ (∀ y ∈ K, -y ∈ K)
        ClosedSlabFlowRegularity T X v' → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
        ContDiffOn ℝ ∞ normal S →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        ProfileTotalJetBound T v' N 0 A r Hv → ProfileTotalJetBound T normal N 0 A r Hb →
        ProfileTotalJetBound T c' N 0 A r Hc → ProfileTotalJetBound T inv N 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) N 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) N 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) N 0 A r Cz → (∀ j, 0 ≤ Cz j) →
        (∀ z ∈ Ω₀, profileAngleDerivative leading z = (fθ z • a₁ z.1,0)) →
        (∀ j ≤ N, 0 ≤ Bphase j) →
        (∀ j ≤ N, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ m, bLin+2 ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j ≤ N → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ∀ (n : ℕ) (hn : 2 ≤ n) (hnN : n < N)
          (P : ClosedSoundProfilePrefix T aWt R N n X normal K old φ amp leading), A ≤ P.A → r ≤ P.r →
          ∃ Q : ClosedSoundProfilePrefix T aWt R N (n+1) X normal K old φ amp leading, A ≤ Q.A ∧ r ≤ Q.r ∧
            (reflectBackground → parity n P → parity (n+1) Q) ∧
            (∀ z, (Q.oscillation 2 z).snd = (P.oscillation 2 z).snd) ∧
            ∃ DM AM DK AK rK DP AP rP : ℝ,
              let q := finiteProfileTimeGrade N n
              let Hm := P.meanCap
              let Hu := P.oscillationCap
              let meanBudget := closedProfileMeanArrayBudget Cs Cd Ce T Plo P.A P.r H Bc
                (closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu) aWt bLin dHigh q
              let Hm₁ := Function.update Hm n (fun _ => DM)
              let transverseBudget := closedTransverseProfileArrayBudget Cgraph Cmix Cslow Ctransport Cforce T (s:ℝ)
                aWt R Δ Jdet dY AM P.r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop ‖R₀.toContinuousLinearMap‖
                q n Hv Hb Hc Hi Hm₁ Hu
              let CV (i j : ℕ) := Hm₁ i j+Peak*Hu i j
              let Lsrc := closedAcousticInputUniformWordCap n q Cz Hb CV Hm₁ Hu (Hu n) (fun _ => DK)
              let soundBudget := closedLongitudinalStepArrayBudget Csound (max AM AK) (max (2*P.r) rK) θ H
                dSound (∑ j ∈ range (q+1), Hc j) (∑ j ∈ range (q+1), Hb j) Lsrc Lsrc m₀
              0 ≤ DM ∧ P.A ≤ AM ∧ 0 ≤ DK ∧ 0 ≤ AK ∧ 1 ≤ rK ∧
              DM = meanBudget.1 ∧ AM = meanBudget.2 ∧ DK = transverseBudget.1 ∧ AK = transverseBudget.2.1 ∧
              rK = transverseBudget.2.2 ∧ DP = soundBudget.1 ∧ rP = soundBudget.2 ∧ AP = max AM AK+θ*(1+max AM AK) ∧
              Q.A = max P.A (max AM (max AK AP)) ∧ Q.r = max P.r (max rK rP) ∧
              Q.meanCap = Function.update Hm₁ (n+1) 0 ∧
              Q.oscillationCap = Function.update (Function.update Hu n (fun j => Hu n j+DK)) (n+1) (fun _ => DP) := by
  obtain ⟨ε,C,Cs,Cd,Ce,Csound,Cgraph,Cmix,Cslow,Ctransport,Cforce,dHigh,hε,hC,hCs,hCd,hCe,hCsound,hCgraph,
    hCmix,hCslow,hCtransport,hCforce,hStep⟩ := exists_actualFiniteProfileStep_with_all_costs_and_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,Csound,Cgraph,Cmix,Cslow,Ctransport,Cforce,dHigh,hε,hC,hCs,hCd,hCe,hCsound,hCgraph,
    hCmix,hCslow,hCtransport,hCforce,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak normal Bphase
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ g Hv Hb Hc Hi Cz a₁ φ f fθ N hN dSound hdSound
    Ω₀ direction R₀ e grad old inv Kjet amp leading Z Ωfull parity reflectBackground
    hFlowReg hXS hYS hNormal hPhase hMom hVelHist hCurvHist hg hHist hProp hPeakAmp hNonzero hPos hvJet hbJet hcJet hiJet
    hYDisp hYDet hDXpos hXDisp hXDet hDY hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth
    hOldJet hCz hLeadingθ hBphase hbWords hBgHigh hZ
  have hKjet (j : ℕ) : 0 ≤ Kjet j := mul_nonneg hH (profileTimeFactor_nonneg hL j)
  have hr₀' := zero_le_one.trans hr
  intro n hn hnN P hPA hPr
  let q := finiteProfileTimeGrade N n
  let Ω := S ×ˢ (univ : Set ℝ)
  let levels := Finset.Icc 1 n
  let lower := Finset.Icc 1 (n-1)
  have hq₃ : 3 ≤ q := by unfold q finiteProfileTimeGrade; omega
  have hqN : q ≤ N := by unfold q finiteProfileTimeGrade; omega
  have hq'N : q-1 ≤ N := (Nat.sub_le _ _).trans hqN
  have hOtherGrade {i : ℕ} (hi : i ≤ n) : q ≤ finiteProfileTimeGrade N i := by
    unfold q finiteProfileTimeGrade
    omega
  have hDXpos' (t : I) (j : ℕ) (hj : 0 < j) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j P.A ρpos :=
    (hDXpos t j hj x).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_parameters hPA (zero_le_one.trans hρpos) le_rfl j) hDpos)
  have hDY' (t : I) (j : ℕ) (hj : 0 < j) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => Y (t,y)) x‖ ≤ dY*weight j P.A P.r :=
    (hDY t j hj x).trans (mul_le_mul_of_nonneg_left (weight_le_of_parameters hPA hr₀' hPr j) hdY)
  obtain ⟨ell,slong,hEllSmooth,hSlong,hUlong⟩ := P.incoming_polarized
  let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
  let V₀ := Function.update V n (P.oscillation n)
  have hV₀ : V₀ = V := by
    funext i
    by_cases he : i=n
    · subst i
      rw [show V₀ n = P.oscillation n from Function.update_self _ _ _]
      funext z
      change P.oscillation n z = P.mean n z.1+P.oscillation n z
      rw [P.mean_incoming_zero]
      exact (zero_add (P.oscillation n z)).symm
    · exact Function.update_of_ne he _ _
  have hFirst : V₀ 1 = leading := by
    rw [hV₀]
    funext z
    change P.mean 1 z.1+P.oscillation 1 z = _
    rw [P.mean_first_zero,P.first_eq]
    exact zero_add _
  have hCancel₀ (j : ℕ) (hj : j < n) : EqOn (soundProfileCoefficient N j old φ V₀) 0 Ω₀ := by
    rw [hV₀]
    exact P.coefficients_zero j hj
  have hPhaseWords (j : ℕ) (hj : j < q) (t : I) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
        Bphase j*weight (m+j) P.A P.r :=
    (hbWords j (hj.le.trans hqN) t m x).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_parameters hPA hr₀' hPr (m+j)) (hBphase j (hj.le.trans hqN)))
  have hParentWords (t : I) (j : ℕ) (hj : j < q) (m : ℕ) (x : Space) :
      ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) P.A P.r :=
    (hZ t j (hj.le.trans hqN) m x).trans
      (mul_le_mul_of_nonneg_left (weight_le_of_parameters hPA hr₀' hPr (m+j)) hH)
  have hBgHigh' (m : ℕ) (hm : bLin+2 ≤ m) : manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m P.A P.r :=
    (hBgHigh m hm).trans (mul_le_mul_of_nonneg_left (weight_le_of_parameters hPA hr₀' hPr m) hBc)
  have hMold (i : ℕ) (hi : i ∈ lower) : ClosedProfileCylinderBounds T aWt R P.A P.r q (fun _ => 1)
      (P.mean i ∘ Prod.fst) (P.meanCap i) :=
    (P.mean_bounds i hi).mono le_rfl (zero_le_one.trans P.radius_one_le) le_rfl
      (hOtherGrade ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _))) (fun j _ => (P.caps_nonneg i j).1)
  have hUold (i : ℕ) (hi : i ∈ levels) : ClosedProfileCylinderBounds T aWt R P.A P.r
      (q+(if i=n then 1 else 0)) amp (P.oscillation i) (P.oscillationCap i) :=
    (P.oscillation_bounds i hi).mono le_rfl (zero_le_one.trans P.radius_one_le) le_rfl
      (Nat.add_le_add_right (hOtherGrade (Finset.mem_Icc.mp hi).2) _) (fun j _ => (P.caps_nonneg i j).2)
  have hnMem : n ∈ levels := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
    hDMnum,hAMnum,hDPnum,hrPnum,hAPnum,hDKnum,hAKnum,hrKnum,_,
    hG,hGForce,hMn,hMn₀,hMeanRate,hRo,hRoEq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,hκRate,hRn,hRnEq,
    hUn,hUnAng,hUnOff,hPnext,hPnextOff,hPnextAng,hCancel,hRefStep,hBounds⟩ :=
    hStep hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin P.exponent_nonneg P.radius_one_le hH hBc hPeak hn hq₃
      normal P.mean P.oscillation Bphase P.meanCap P.oscillationCap s hα hℓ hdY hL hθ hθ₁ hρpos hDpos
      hKh hLv hJprop hGap hOl hKclosed hBall hCover hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ hnN hdSound
      hFlowReg hXS hYS hNormal hEllSmooth hSlong hPhase hMom hVelHist hCurvHist
      (fun i hi => ⟨P.oscillation_smooth i hi,fun z hz => (P.oscillation_periodic i hi z hz).1⟩)
      P.mean_smooth P.oscillation_support (fun z hz => (P.oscillation_periodic n hnMem z hz).2) hUlong
      hg hHist hProp hPeakAmp hNonzero hPos P.caps_nonneg
      (hvJet.mono_weight hPA hr₀' hPr hq'N (fun j _ => (hPos j).1))
      (hbJet.mono_weight hPA hr₀' hPr hqN (fun j _ => (hPos j).2.1))
      (hcJet.mono_weight hPA hr₀' hPr hqN (fun j _ => (hPos j).2.2.1))
      (hiJet.mono_weight hPA hr₀' hPr hq'N (fun j _ => (hPos j).2.2.2))
      hYDisp hYDet hDXpos' hXDisp hXDet hDY'
      (hKjetX.mono_weight hPA hr₀' hPr hqN (fun j _ => hKjet j))
      (hKjetY.mono_weight hPA hr₀' hPr hqN (fun j _ => hKjet j))
      (hKjetV.mono_weight hPA hr₀' hPr hqN (fun j _ => hKjet j))
      hSpeed hφ hGrad hTransport hOrth
      (fun z _ => congrFun hFirst z)
      (fun z hz => by change profileAngleDerivative (V₀ 1) z = _; rw [hFirst]; exact hLeadingθ z hz)
      hCancel₀ hCz
      (hOldJet.mono_weight hPA hr₀' hPr hqN (fun j _ => hCz j))
      (fun j hj => hBphase j (hj.le.trans hqN)) hPhaseWords
      (fun i hi t j hj m => by simpa only [inv_one] using hMold i hi t j hj m)
      (fun i hi t j hj m => hUold i hi t j hj m) hBgHigh' hParentWords
  let Pnext (z : SpaceTime × ℝ) := longitudinalProfile (2*Real.pi) (c' z.1) (normal z.1) (fun β => Rnew (z.1,β)) z.2
  let Un : SoundProfile := P.oscillation n+(fun z => (κ z,0))
  obtain ⟨hNextEll,hNextSlong,hNextPolar⟩ := longitudinalProfile_closedCoefficients
    (p := 2*Real.pi) normal c' Rnew hNormal hNonzero hPnext
  have hArrays (t : I) (j : ℕ) (hj : j ≤ q) (m : ℕ) := hBounds t j hj m
  have hMnB : ClosedProfileCylinderBounds T aWt R AM P.r q (fun _ => 1) (Mn ∘ Prod.fst) (fun _ => DM) := by
    intro t j hj m
    obtain ⟨h₂,hb₂,h₀,hb₀,_⟩ := hArrays t j hj m
    simpa only [inv_one] using And.intro h₂ (And.intro hb₂ (And.intro h₀ hb₀))
  have hUnB : ClosedProfileCylinderBounds T aWt R (max P.A AK) (max P.r rK) q amp Un
      (fun j => P.oscillationCap n j+DK) := by
    intro t j hj m
    obtain ⟨_,_,_,_,h₂,hb₂,h₀,hb₀,_⟩ := hArrays t j hj m
    exact ⟨h₂,hb₂,h₀,hb₀⟩
  have hPnextB : ClosedProfileCylinderBounds T aWt R AP rP q amp Pnext (fun _ => DP) := by
    intro t j hj m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hArrays t j hj m
    exact h
  obtain ⟨Q,hQM,hQU,hQMc,hQUc,hQA,hQr⟩ := P.advance hn hnN Mn Un Pnext hDM hDK hDP' hrP
    hMn hMn₀ hMnB hUn hUnAng hUnOff hUnB hPnext (fun z hz => ⟨(hPnextAng z hz).1,(hPnextAng z hz).2.1⟩)
    hPnextOff hPnextB ⟨_,_,hNextEll,hNextSlong,hNextPolar⟩ hCancel
  refine ⟨Q,?_,?_,?_,?_,?_⟩
  · rw [hQA]
    exact hPA.trans (le_max_left _ _)
  · rw [hQr]
    exact hPr.trans (le_max_left _ _)
  · rintro ⟨hOldRef,hNormalRef,hXRef,hKRef⟩ hPrevRef
    have hInParity (i : ℕ) (hi : i ∈ levels) (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
        V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w) := by
      rw [hV₀]
      exact hPrevRef i hi w hw
    obtain ⟨_,hMnRef,_,hUnRef,hPRef⟩ := hRefStep hOldRef hNormalRef hXRef hKRef hInParity
    intro i hi w hw
    change Q.mean i (soundSpaceReflect w.1)+Q.oscillation i (soundProfileInputReflect w) =
      soundStateReflect (Q.mean i w.1+Q.oscillation i w)
    rw [hQM,hQU]
    by_cases hnext : i=n+1
    · subst i
      simp only [Function.update_self,Pi.zero_apply,zero_add]
      exact hPRef w hw
    · simp only [Function.update_of_ne hnext]
      by_cases hc : i=n
      · subst i
        simp only [Function.update_self]
        have hCurrent : Un (soundProfileInputReflect w) = soundStateReflect (Un w) := hUnRef w hw
        rw [hMnRef w.1 hw.1,hCurrent,map_add]
      · simp only [Function.update_of_ne hc]
        obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
        have hi' : i ∈ levels := Finset.mem_Icc.mpr ⟨hlo,by omega⟩
        exact hPrevRef i hi' w hw
  · intro z
    rw [hQU,Function.update_of_ne (show 2 ≠ n+1 by omega)]
    by_cases hn₂ : n=2
    · subst n
      simp only [Function.update_self,Un,Pi.add_apply,Prod.snd_add,add_zero]
    · rw [Function.update_of_ne (Ne.symm hn₂)]
  · exact ⟨DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDMnum,hAMnum,hDKnum,hAKnum,hrKnum,
      hDPnum,hrPnum,hAPnum,hQA,hQr,hQMc,hQUc⟩

end ChaplyginBlowup.Acoustic
