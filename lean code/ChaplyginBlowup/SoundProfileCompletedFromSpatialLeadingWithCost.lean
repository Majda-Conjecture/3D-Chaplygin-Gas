import ChaplyginBlowup.SoundProfileFirstAcousticSoundReadout
import ChaplyginBlowup.SoundProfileActualFiniteInductionWithCost
import ChaplyginBlowup.SoundProfileFirstPrefixBudgetReadout
import ChaplyginBlowup.SoundProfileFirstPrefixMajorant
import ChaplyginBlowup.SoundProfileFirstPrefixFromSpatialLeading
import ChaplyginBlowup.ProfileGeometryTotalJetReadout

/-! Construct the completed family from the actual leading wave on
the fixed exact background. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz EulerLinearDuhamel

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
/-- The completed finite field retains the literal second sound
component used in the signed enthalpy Hessian. -/
theorem exists_completedSoundProfilePrefix_of_spatialLeading_with_commonCost
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
    ∀ aWt : ℝ, ∃ Cmajor : ℝ, 1 ≤ Cmajor ∧
    ∀ (degree : ℕ), 101 ≤ degree →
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
        (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (fAngle : ℝ → ℝ)
        {N : ℕ} (_ : 2 ≤ N) {dSound : ℝ} (_ : 0 < dSound),
        let direction := transverseLabelAngleAxis
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let f (z : SpaceTime × ℝ) := fAngle z.2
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
        ProfileTotalJetBound T v' N 0 A r Hv → ProfileTotalJetBound T normal (N+1) 0 A r Hb →
        ProfileTotalJetBound T c' (N+1) 0 A r Hc → ProfileTotalJetBound T inv N 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) (N+1) 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) (N+1) 0 A r Cz → (∀ j, 0 ≤ Cz j) →
        (∀ j ≤ N, 0 ≤ Bphase j) →
        (∀ j ≤ N, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ m, bLin+2 ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j ≤ N → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ContDiffOn ℝ ∞ a₁ S → ContDiff ℝ ∞ fAngle →
        Function.Periodic fAngle (2*Real.pi) → averageOf (2*Real.pi) fAngle = 0 →
        (∀ z ∈ Si, materialDerivative v' a₁ z = amplitudeRhs (velocityJacobian v' z) (normal z) (a₁ z)) →
        (∀ (t : I) y, y ∉ K → a₁ (t,X (t,y)) = 0) →
        ∀ {H₂ H₀ : ℝ}, 0 ≤ H₂ → 0 ≤ H₀ →
        (∀ (t : I) m,
          let J := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => fAngle z.2.2 • a₁ (z.1,z.2.1)) 0 t m
          MemLp J 2 (profileCylinderMeasure aWt R) ∧ lpNorm J 2 (profileCylinderMeasure aWt R) ≤ H₂*weight m A r ∧
          MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
        ∀ {Ξ ΞA : ℝ}, 1 ≤ ΞA → ΞA ≤ Ξ → 1+A ≤ ΞA → Real.log Plo ≤ ΞA →
        θ = (2*(((N+1:ℕ):ℝ)+1))⁻¹ →
        (T ≤ Real.exp Ξ ∧ Δ ≤ Real.exp Ξ ∧ Jdet ≤ Real.exp Ξ ∧ Δinv ≤ Real.exp Ξ ∧ Jinv ≤ Real.exp Ξ ∧
          dY ≤ Real.exp Ξ ∧ 1+H ≤ Real.exp Ξ ∧ L ≤ Real.exp Ξ ∧ ρpos ≤ Real.exp Ξ ∧ Dpos ≤ Real.exp Ξ ∧
          Peak ≤ Real.exp Ξ ∧ Bc ≤ Real.exp Ξ ∧ Lv ≤ Real.exp Ξ ∧ Jprop ≤ Real.exp Ξ ∧
          (1-Kh*((s:ℝ)/Real.pi)^2)⁻¹ ≤ Real.exp Ξ ∧ dSound⁻¹ ≤ Real.exp Ξ ∧ ‖m₀‖⁻¹ ≤ Real.exp Ξ) →
        (∀ j ≤ N+1, Bphase j ≤ Real.exp Ξ ∧ Cz j ≤ Real.exp Ξ ∧ Hv j ≤ Real.exp Ξ ∧
          Hb j ≤ Real.exp Ξ ∧ Hc j ≤ Real.exp Ξ ∧ Hi j ≤ Real.exp Ξ) →
        r ≤ Real.exp Ξ → H₂ ≤ Real.exp Ξ → H₀ ≤ Real.exp Ξ →
        let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
        ∃ P : ClosedSoundProfilePrefix T aWt R N N X normal K old φ amp leading,
          A ≤ P.A ∧ r ≤ P.r ∧
          (reflectBackground → Function.Odd fAngle →
            (∀ z ∈ S, a₁ (soundSpaceReflect z) = a₁ z) → parity N P) ∧
          (∀ (t : I) (x : Space) (β : ℝ),
            (P.oscillation 2 ((t,x),β)).snd =
              (2*⟪normal (t,x),velocityJacobian v' (t,x) (a₁ (t,x))⟫/
                (c' (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) fAngle β) ∧
          P.CommonCostBound (Lmajor (N-2)*Ξ) (Lmajor (N-2)*ΞA) := by
  obtain ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,finish⟩ := exists_completedSoundProfilePrefix_of_actualBackground_with_commonCost
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,?_⟩
  obtain ⟨Cg,Ct,Cs₁,hCg,hCt,hCs₁,makeFirst⟩ := exists_actualFirstSoundProfilePrefix_of_spatialLeading_with_cost
  obtain ⟨C₀,hC₀,firstNumbers⟩ := ClosedSoundProfilePrefix.first_cost_envelope
  intro aWt
  obtain ⟨Cprofile,hCprofile,finishCost⟩ := finish aWt
  let Cfirst := max (2*firstSoundProfileLogCostConstant C₀ Cg Ct Cs₁) (2*Real.exp 1)
  let Cmajor := max Cprofile Cfirst
  have hCmaj : 1 ≤ Cmajor := hCprofile.trans (le_max_left _ _)
  refine ⟨Cmajor,hCmaj,?_⟩
  intro degree hDegree
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak normal Bphase
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ g Hv Hb Hc Hi Cz a₁ φ fAngle N hN dSound hdSound
    direction R₀ e grad old inv Kjet amp f leading Z Ωfull parity reflectBackground
    hFlowReg hXS hYS hNormal hPhase hMom hVelHist hCurvHist hg hHist hProp hPeakAmp hNonzero hPos hvJet hbJet hcJet hiJet
    hYDisp hYDet hDXpos hXDisp hXDet hDY hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth
    hOldJet hCz hBphase hbWords hBgHigh hZ ha₁ hf hPer hZeroMean hAmplitude hSupport H₂ H₀ hH₂ hH₀ hFirstWords
    Ξ ΞA hΞA hΞ hAXi hLogPlo hΘ hGeo hFixed hRadius hUpper₂ hUpper₀ Lmajor
  subst θ
  let Ω₀ := Si ×ˢ (univ : Set ℝ)
  let fθ (z : SpaceTime × ℝ) := deriv fAngle z.2
  let Ccap := ∑ j ∈ range (N+2), Hc j
  let Bcap := ∑ j ∈ range (N+2), Hb j
  have hCcap : 0 ≤ Ccap := sum_nonneg fun j _ => (hPos j).2.2.1
  have hBcap : 0 ≤ Bcap := sum_nonneg fun j _ => (hPos j).2.1
  have hCdom (j : ℕ) (hj : j ≤ N+1) : Hc j ≤ Ccap :=
    single_le_sum (fun k _ => (hPos k).2.2.1) (mem_range.mpr (by omega))
  have hBdom (j : ℕ) (hj : j ≤ N+1) : Hb j ≤ Bcap :=
    single_le_sum (fun k _ => (hPos k).2.1) (mem_range.mpr (by omega))
  have hr₀ := zero_le_one.trans hr
  have hr₂ : 1 ≤ 2*r := by linarith only [hr]
  have hR₂ : r ≤ 2*r := by linarith only [hr]
  have hRpos : 0 < R := (pow_pos (zero_lt_two.trans_le hPwt) 45).trans_le hR
  have hN₁ : N ≤ N+1 := Nat.le_succ N
  have hKjet (j : ℕ) : 0 ≤ Kjet j := mul_nonneg hH (profileTimeFactor_nonneg hL j)
  have hAmp (t : I) : 0 < amp t := mul_pos hα (hg t)
  have hContain : transverseLabelAngleRegion ℓ ⊆ Ol ×ˢ (univ : Set ℝ) :=
    fun _ hz => ⟨hCover hz.1,mem_univ _⟩
  have hZsmooth : ContDiffOn ℝ ∞ (soundFibreEquiv ∘ old) S :=
    soundFibreEquiv.contDiff.comp_contDiffOn (hvS.prodMk hcS)
  have hLift := hOldJet.labelAngleLift hT hr₀ hCz hZsmooth
  have hLeadingθ (z : SpaceTime × ℝ) (hz : z ∈ Ω₀) :
      profileAngleDerivative leading z = (fθ z • a₁ z.1,0) := by
    have hLeading : ContDiffOn ℝ ∞ leading Ω₀ :=
      ((hf.comp contDiff_snd).contDiffOn.smul
        (ha₁.comp contDiff_fst.contDiffOn (fun _ w => ⟨Ioo_subset_Icc_self w.1.1,w.1.2⟩))).prodMk contDiffOn_const
    have hOpen : IsOpen Ω₀ := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
    have hDiff := (hLeading.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have h := hDiff.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have hl : HasDerivAt (fun β => leading (z.1,β)) (profileAngleDerivative leading z) z.2 := by
      simpa only [Function.comp_def,profileAngleDerivative,comp_apply,inr_apply] using h.hasDerivAt
    have hr' : HasDerivAt (fun β => leading (z.1,β)) (fθ z • a₁ z.1,0) z.2 :=
      (((hf.differentiable (by simp) z.2).hasDerivAt).smul_const (a₁ z.1)).prodMk (hasDerivAt_const z.2 (0:ℝ))
    exact hl.deriv.symm.trans hr'.deriv
  obtain ⟨P₀,hP₀A,hP₀r,_,hP₀Sound,hBaseA,hBaseR,hBaseM,hBaseU,hBaseParity⟩ := makeFirst
    (r := 2*r) hT ha hRpos hA hr₂ hρpos hH hL hθ hθ₁ hDpos hdY hH₂ hH₀ hdSound hCcap hBcap
    hOl hKclosed (hBall.trans hCover) hBall hContain X Y v' normal a₁ c' φ fAngle Cz hN hm₀ amp
    hFlowReg hXS hYS hvS hNormal ha₁ hcS hφ hf hPer hZeroMean hAmp
    (fun t x => (hXY t t.property x).2) (fun t x => (hXY t t.property x).1) hPhase
    (fun z hz => ⟨ne_of_gt (hd.trans_le (hRange z.1 hz.1 z.2).1),hNonzero z hz⟩) hGrad
    (fun z hz => ⟨hTransport hz,hOrth z hz⟩) hAmplitude hSupport hSpeed
    (hKjetX.mono_weight le_rfl hr₀ hR₂ le_rfl (fun j _ => hKjet j))
    (hKjetY.mono_weight le_rfl hr₀ hR₂ le_rfl (fun j _ => hKjet j))
    (hKjetV.mono_weight le_rfl hr₀ hR₂ le_rfl (fun j _ => hKjet j))
    ((hcJet.mono_budget hr₀ hCdom).mono_weight le_rfl hr₀ hR₂ le_rfl (fun _ _ => hCcap))
    ((hbJet.mono_budget hr₀ hBdom).mono_weight le_rfl hr₀ hR₂ le_rfl (fun _ _ => hBcap))
    hYDisp hYDet hDXpos hXDisp hXDet
    (fun t m hm x => (hDY t m hm x).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_parameters le_rfl hr₀ hR₂ m) hdY)) (fun j _ => hCz j)
    (fun t j hj m x => by
      change ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => (soundFibreEquiv ∘ old) (s,y.1)) I t) x m‖ ≤ _
      exact (by simpa only [Nat.add_zero] using hLift t j hj x m))
    (fun t m => by
      obtain ⟨h₂,b₂,h₀,b₀⟩ := hFirstWords t m
      have hW := weight_le_of_parameters (a := A) le_rfl hr₀ hR₂ m
      exact ⟨h₂,b₂.trans (mul_le_mul_of_nonneg_left hW hH₂),h₀,b₀.trans (mul_le_mul_of_nonneg_left hW hH₀)⟩)
  have hΞ₁ := hΞA.trans hΞ
  let Q := ((N+1:ℕ):ℝ)+1
  let Ufirst := Ξ+Q
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg (N+1))
  have hQ₀ := zero_le_one.trans hQ
  have hXiU : Ξ ≤ Ufirst := le_add_of_nonneg_right hQ₀
  have lift {x : ℝ} (hx : x ≤ Real.exp Ξ) : x ≤ Real.exp Ufirst := hx.trans (Real.exp_le_exp.mpr hXiU)
  have hR₁ : 1 ≤ R := (one_le_pow₀ (one_le_two.trans hPwt)).trans hR
  have hFirstGeo := hGeo
  obtain ⟨_,hΔcap,hJcap,hΔicap,hJicap,hdYcap,hHcap,hLcap,hρcap,hDcap,_,_,_,_,_,hdcap,hmcap⟩ := hFirstGeo
  have hQe : ((N+2:ℕ):ℝ) = Q := by simp only [Q,Nat.cast_add,Nat.cast_one]; ring
  have hCcapU : Ccap ≤ Real.exp Ufirst := by
    apply (sum_range_le_exp_of_le_exp (N+2) (fun j hj => (hFixed j (Nat.le_of_lt_succ hj)).2.2.2.2.1)).trans
    exact Real.exp_le_exp.mpr (by rw [hQe])
  have hBcapU : Bcap ≤ Real.exp Ufirst := by
    apply (sum_range_le_exp_of_le_exp (N+2) (fun j hj => (hFixed j (Nat.le_of_lt_succ hj)).2.2.2.1)).trans
    exact Real.exp_le_exp.mpr (by rw [hQe])
  have hR₂U : 2*r ≤ Real.exp Ufirst := by
    dsimp only [Ufirst]
    rw [Real.exp_add]
    have h₂ := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hQ)
    exact (mul_le_mul h₂ hRadius hr₀ (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hFrame : ‖R₀.toContinuousLinearMap‖ ≤ Real.exp Ufirst :=
    R₀.norm_toContinuousLinearMap_le.trans (Real.one_le_exp (zero_le_one.trans (hΞ₁.trans hXiU)))
  obtain ⟨hBaseAD,hBaseRD,hBaseCaps⟩ := firstNumbers P₀ (Cg := Cg) (Ct := Ct) (Cs := Cs₁) (ρ := ρpos)
    (dY := dY) (Dpos := Dpos) (H := H) (L := L) (m₀ := m₀) Cz
    (hΞ₁.trans hXiU) hCg.le hCt.le hCs₁.le hA hAXi (hΞ.trans hXiU) hr₂ hR₂U hρpos (lift hρcap)
    hH (lift ((le_add_of_nonneg_left zero_le_one).trans hHcap)) hL (lift hLcap) (norm_nonneg _) hFrame
    ha ((le_abs_self _).trans hAbs) hR₁ hDpos (lift hDcap) hdY (lift hdYcap)
    ((norm_nonneg _).trans (hYDisp s 0)) (lift hΔicap) ((abs_nonneg _).trans (hYDet s 0)) (lift hJicap)
    ((norm_nonneg _).trans (hXDisp s 0)) (lift hΔcap) ((abs_nonneg _).trans (hXDet s 0)) (lift hJcap)
    hH₂ (lift hUpper₂) hH₀ (lift hUpper₀) hdSound (lift hdcap) hm₀ (lift hmcap) hCcap hCcapU hBcap hBcapU
    (fun j hj => ⟨hCz j,lift (hFixed j hj).2.1⟩) hBaseA hBaseR hBaseM hBaseU
  have hScale : Ufirst ≤ 2*Q*Ξ := by
    have h₀ := le_mul_of_one_le_left (zero_le_one.trans hΞ₁) hQ
    have h₁ := le_mul_of_one_le_right hQ₀ hΞ₁
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  obtain ⟨hBaseLog,hBaseDer⟩ := firstSoundProfileLogCosts_le_majorant hC₀ hCg.le hCt.le hCs₁.le
    ((le_max_left _ _).trans (le_max_right Cprofile Cfirst)) ((le_max_right _ _).trans (le_max_right Cprofile Cfirst))
    N degree ((by decide : 66 ≤ 101).trans hDegree) (zero_le_one.trans (hΞ₁.trans hXiU))
    (zero_le_one.trans hΞ₁) (zero_le_one.trans hΞA) hScale
  have hBase : P₀.CommonCostBound (Lmajor 0*Ξ) (Lmajor 0*ΞA) :=
    ⟨hBaseAD.trans hBaseDer,hBaseRD.trans (Real.exp_le_exp.mpr hBaseLog),fun i _ j =>
      let ⟨hM,hU⟩ := hBaseCaps i j
      ⟨hM.trans (Real.exp_le_exp.mpr hBaseLog),hU.trans (Real.exp_le_exp.mpr hBaseLog)⟩⟩
  obtain ⟨P,hPA,hPr,hParity,hKeepSound,hCommon⟩ := finishCost Cmajor degree (le_max_left _ _) hDegree hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    hcExt hcLo hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
    hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog hP hPwt ha hAbs hR
    hTP hdp hDp hCp hIp hκp hMP hVel hJac hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll
    Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate hKflow hKflowP hFwd hInvF hMargin
    hA hr hH hBc hPeak normal Bphase s hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap hOl hKclosed hBall hCover
    hm₀ g Hv Hb Hc Hi Cz a₁ φ f fθ hN hdSound hFlowReg hXS hYS hNormal hPhase hMom hVelHist hCurvHist hg hHist hProp
    hPeakAmp hNonzero hPos hvJet
    (hbJet.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => (hPos j).2.1))
    (hcJet.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => (hPos j).2.2.1)) hiJet
    hYDisp hYDet hDXpos hXDisp hXDet hDY
    (hKjetX.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => hKjet j))
    (hKjetY.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => hKjet j))
    (hKjetV.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => hKjet j))
    hSpeed hφ hGrad hTransport hOrth
    (hOldJet.mono_weight le_rfl hr₀ le_rfl hN₁ (fun j _ => hCz j)) hCz hLeadingθ
    hBphase hbWords hBgHigh hZ hΞA hΞ hLogPlo rfl hGeo (fun j hj => hFixed j (hj.trans hN₁))
    P₀ hP₀A (hR₂.trans hP₀r) hBase
  refine ⟨P,hPA,hPr,?_,?_,hCommon⟩
  · intro hBg hOddF hEvenA
    apply hParity hBg (hBaseParity hOddF ?_)
    intro t x
    have ht : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have h := hBg.1 ((t:ℝ),x) ht
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h,hBg.2.1 ((t:ℝ),x) ht,hEvenA ((t:ℝ),x) ht⟩
  · intro t x β
    let w : SpaceTime × ℝ := ((t,x),β)
    have hTime : w.1 ∈ S := ⟨t.property,mem_univ _⟩
    have h := closedFirstLongitudinalProfile_snd_eq (T := T) (p := 2*Real.pi)
      v' c' normal a₁ fAngle hf hvS hcS ha₁ w ⟨hTime,mem_univ _⟩ (hNonzero w.1 hTime)
    rw [hKeepSound w,hP₀Sound]
    exact h

end ChaplyginBlowup.Acoustic
