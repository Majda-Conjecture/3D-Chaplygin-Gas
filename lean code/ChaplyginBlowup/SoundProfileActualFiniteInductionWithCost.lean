import ChaplyginBlowup.SoundProfileActualFiniteAdvance
import ChaplyginBlowup.SoundProfileActualStepLogCosts
import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! The actual finite-profile induction with its two quantitative costs.
The same prefixes carry the cancellation, reflection and second sound. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz EulerLinearDuhamel

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 120000000 in
/-- Iterate the actual solves with the manuscript polynomial majorant on
the same prefixes, keeping the retained second sound and reflection. -/
theorem exists_completedSoundProfilePrefix_of_actualBackground_with_commonCost
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
    ∀ aWt : ℝ, ∃ Cprofile : ℝ, 1 ≤ Cprofile ∧
    ∀ (Cmajor : ℝ) (degree : ℕ), Cprofile ≤ Cmajor → 101 ≤ degree →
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
        ∀ {Plo Pwt R : ℝ}, 2 ≤ Plo → 2 ≤ Pwt → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → Pwt^45 ≤ R →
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
        ∀ {Ξ ΞA : ℝ}, 1 ≤ ΞA → ΞA ≤ Ξ → Real.log Plo ≤ ΞA →
        θ = (2*(((N+1:ℕ):ℝ)+1))⁻¹ →
        (T ≤ Real.exp Ξ ∧ Δ ≤ Real.exp Ξ ∧ Jdet ≤ Real.exp Ξ ∧ Δinv ≤ Real.exp Ξ ∧ Jinv ≤ Real.exp Ξ ∧
          dY ≤ Real.exp Ξ ∧ 1+H ≤ Real.exp Ξ ∧ L ≤ Real.exp Ξ ∧ ρpos ≤ Real.exp Ξ ∧ Dpos ≤ Real.exp Ξ ∧
          Peak ≤ Real.exp Ξ ∧ Bc ≤ Real.exp Ξ ∧ Lv ≤ Real.exp Ξ ∧ Jprop ≤ Real.exp Ξ ∧
          (1-Kh*((s:ℝ)/Real.pi)^2)⁻¹ ≤ Real.exp Ξ ∧ dSound⁻¹ ≤ Real.exp Ξ ∧ ‖m₀‖⁻¹ ≤ Real.exp Ξ) →
        (∀ j ≤ N, Bphase j ≤ Real.exp Ξ ∧ Cz j ≤ Real.exp Ξ ∧ Hv j ≤ Real.exp Ξ ∧
          Hb j ≤ Real.exp Ξ ∧ Hc j ≤ Real.exp Ξ ∧ Hi j ≤ Real.exp Ξ) →
        let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
        ∀ P₀ : ClosedSoundProfilePrefix T aWt R N 2 X normal K old φ amp leading,
          A ≤ P₀.A → r ≤ P₀.r → P₀.CommonCostBound (Lmajor 0*Ξ) (Lmajor 0*ΞA) →
          ∃ P : ClosedSoundProfilePrefix T aWt R N N X normal K old φ amp leading, A ≤ P.A ∧ r ≤ P.r ∧
            (reflectBackground → parity 2 P₀ → parity N P) ∧
            (∀ z, (P.oscillation 2 z).snd = (P₀.oscillation 2 z).snd) ∧
            P.CommonCostBound (Lmajor (N-2)*Ξ) (Lmajor (N-2)*ΞA) := by
  obtain ⟨ε,C,Cs,Cd,Ce,Csound,Cgraph,Cmix,Cslow,Ctransport,Cforce,dHigh,hε,hC,hCs,hCd,hCe,hSound,hGraph,hMix,
    hSlow,hTransport,hForce,finishStep⟩ :=
    exists_actualSoundProfilePrefixAdvanceFamily basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,?_⟩
  intro aWt
  obtain ⟨Clog,Cder,hClog,hCder,numbers⟩ := closedActualFiniteProfileStepCosts_le_exp
    Cs Cd Ce Csound Cgraph Cmix Cslow Ctransport Cforce aWt bLin dHigh
    hCs.le hCd.le hCe.le hSound.le hGraph.le hMix.le hSlow.le hTransport.le hForce.le
  let Cprofile := max (Clog+1) Cder
  have hCprofile_one : 1 ≤ Cprofile := hCder.trans (le_max_right _ _)
  refine ⟨Cprofile,hCprofile_one,?_⟩
  intro Cmajor degree hCmajor hDegree
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak normal Bphase
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ g Hv Hb Hc Hi Cz a₁ φ f fθ N hN dSound hdSound
    Ω₀ direction R₀ e grad old inv Kjet amp leading Z Ωfull parity reflectBackground
    hFlowReg hXS hYS hNormal hPhase hMom hVelHist hCurvHist hg hHist hProp hPeakAmp hNonzero hPos hvJet hbJet hcJet hiJet
    hYDisp hYDet hDXpos hXDisp hXDet hDY hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth
    hOldJet hCz hLeadingθ hBphase hbWords hBgHigh hZ Ξ ΞA hΞA hΞ hLogPlo hΘ hGeo hFixed Lmajor P₀ hP₀A hP₀r hBase
  subst θ
  have hOneStep := finishStep hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo
    hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
    hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP
    hVel hJac hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak normal Bphase s hα hℓ hdY hL hθ hθ₁ hρpos hDpos
    hKh hLv hJprop hGap hOl hKclosed hBall hCover hm₀ g Hv Hb Hc Hi Cz a₁ φ f fθ hN hdSound hFlowReg
    hXS hYS hNormal hPhase hMom hVelHist hCurvHist hg hHist hProp hPeakAmp hNonzero hPos hvJet hbJet hcJet hiJet
    hYDisp hYDet hDXpos hXDisp hXDet hDY hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth
    hOldJet hCz hLeadingθ hBphase hbWords hBgHigh hZ
  obtain ⟨hTcap,hΔcap,hJcap,hΔicap,hJicap,hdYcap,hHcap,hLcap,hρcap,hDcap,hPeakcap,hBccap,hLvcap,hJpcap,hGapcap,hdcap,hmcap⟩ := hGeo
  have hΔ₀ := (norm_nonneg _).trans (hXDisp s 0)
  have hJ₀ := (abs_nonneg _).trans (hXDet s 0)
  have hΔi₀ := (norm_nonneg _).trans (hYDisp s 0)
  have hJi₀ := (abs_nonneg _).trans (hYDet s 0)
  have hR₁ : 1 ≤ R := (one_le_pow₀ (one_le_two.trans hPwt)).trans hR
  have hFrame : ‖R₀.toContinuousLinearMap‖ ≤ Real.exp Ξ :=
    R₀.norm_toContinuousLinearMap_le.trans (Real.one_le_exp (zero_le_one.trans (hΞA.trans hΞ)))
  have hCmaj := hCprofile_one.trans hCmajor
  have hFamily (n : ℕ) (hn : 2 ≤ n) (hnN : n ≤ N) :
      ∃ P : ClosedSoundProfilePrefix T aWt R N n X normal K old φ amp leading, A ≤ P.A ∧ r ≤ P.r ∧
        (reflectBackground → parity 2 P₀ → parity n P) ∧
        (∀ z, (P.oscillation 2 z).snd = (P₀.oscillation 2 z).snd) ∧
        P.CommonCostBound (Lmajor (n-2)*Ξ) (Lmajor (n-2)*ΞA) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨P₀,hP₀A,hP₀r,(fun _ h => h),fun _ => rfl,hBase⟩
    | succ n hn ih =>
      have hnN' : n < N := by omega
      obtain ⟨P,hPA,hPr,hPrevRef,hPrevSound,hPrev⟩ := ih hnN'.le
      obtain ⟨Q,hQA,hQr,hStepRef,hStepSound,DM,AM,DK,AK,rK,DP,AP,rP,hDM₀,hAMge,hDK₀,hAK₀,hrK₀,
        hDMeq,hAMeq,hDKeq,hAKeq,hrKeq,hDPeq,hrPeq,hAPeq,hNextA,hNextr,hNextMean,hNextOsc⟩ :=
        hOneStep n hn hnN' P hPA hPr
      let q := finiteProfileTimeGrade N n
      have hqN : q ≤ N := by unfold q finiteProfileTimeGrade; omega
      let Lk := Lmajor (n-2)
      let U := Lk*Ξ
      let UA := Lk*ΞA
      have hLk : 1 ≤ Lk := one_le_finiteSoundProfileLevelMajorant hCmaj N degree (n-2)
      have hUA : 1 ≤ UA := one_le_mul_of_one_le_of_one_le hLk hΞA
      have hXiUA : ΞA ≤ UA := le_mul_of_one_le_left (zero_le_one.trans hΞA) hLk
      have hUAU : UA ≤ U := mul_le_mul_of_nonneg_left hΞ (zero_le_one.trans hLk)
      have hXiU : Ξ ≤ U := le_mul_of_one_le_left (zero_le_one.trans (hΞA.trans hΞ)) hLk
      have lift {x : ℝ} (hx : x ≤ Real.exp Ξ) : x ≤ Real.exp U := hx.trans (Real.exp_le_exp.mpr hXiU)
      obtain ⟨hUV,hAUV,hDM,hDK,hDP,hrK,hrP,hAM,hAK,hAP⟩ := numbers
        (A := P.A) (U := U) (UA := UA) (N+1) n q (by omega) (by omega) (hqN.trans (Nat.le_succ N))
        hUA hUAU P.exponent_nonneg hPrev.1 (one_le_two.trans hP) (hLogPlo.trans hXiUA)
        s.property.1 s.property.2 (lift hTcap) ha ((le_abs_self _).trans hAbs) hR₁
        hΔ₀ (lift hΔcap) hJ₀ (lift hJcap) hΔi₀ (lift hΔicap) hJi₀ (lift hJicap) hdY (lift hdYcap)
        P.radius_one_le hPrev.2.1 hH (lift hHcap) hL (lift hLcap) (zero_le_one.trans hρpos) (lift hρcap)
        hDpos (lift hDcap) hPeak (lift hPeakcap) hBc (lift hBccap) hLv (lift hLvcap) hJprop (lift hJpcap)
        (norm_nonneg _) (lift hFrame) hGap (lift hGapcap) hdSound (lift hdcap) hm₀ (lift hmcap)
        Bphase Hv Hb Hc Hi Cz P.meanCap P.oscillationCap
        (fun j hj => hBphase j (hj.trans ((Nat.sub_le _ _).trans hqN)))
        (fun j hj => lift (hFixed j (hj.trans ((Nat.sub_le _ _).trans hqN))).1)
        hPos (fun j hj => let h := (hFixed j (hj.trans hqN)).2.2; ⟨lift h.1,lift h.2.1,lift h.2.2.1,lift h.2.2.2⟩)
        (fun j hj => ⟨hCz j,lift (hFixed j (hj.trans hqN)).2.1⟩) P.caps_nonneg hPrev.2.2
        hDM₀ (P.exponent_nonneg.trans hAMge) hDK₀ hAK₀ hrK₀ hDMeq hAMeq hDKeq hAKeq hrKeq hDPeq hrPeq hAPeq
      have hNext := P.commonCostBound_advance Q hPrev hUV hAUV hDM hDK hDP hrK hrP hAM hAK hAP
        hNextA hNextr hNextMean hNextOsc
      obtain ⟨hMajorU,hMajorA⟩ := finiteSoundProfileLevelMajorant_step N degree (n-2)
        hCmaj (zero_le_one.trans hClog) ((le_max_left _ _).trans hCmajor)
        ((le_max_right _ _).trans hCmajor) hDegree (hΞA.trans hΞ) (zero_le_one.trans hΞA)
      have hQIndex : n+1-2 = n-2+1 := by omega
      have hCast : (((N+1:ℕ):ℝ)+1) = (N:ℝ)+2 := by push_cast; ring
      have hCommon : Q.CommonCostBound (Lmajor (n+1-2)*Ξ) (Lmajor (n+1-2)*ΞA) := by
        rw [hQIndex]
        apply hNext.mono
        · rw [hCast]; exact hMajorU
        · rw [hCast]; exact hMajorA
      exact ⟨Q,hQA,hQr,(fun hBg hP₀Ref => hStepRef hBg (hPrevRef hBg hP₀Ref)),
        (fun z => (hStepSound z).trans (hPrevSound z)),hCommon⟩
  exact hFamily N hN le_rfl

end ChaplyginBlowup.Acoustic
