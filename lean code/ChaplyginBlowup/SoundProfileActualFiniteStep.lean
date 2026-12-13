import ChaplyginBlowup.SoundProfileMeanStepFromPreceding
import ChaplyginBlowup.SoundProfileTransverseAcousticStep
import ChaplyginBlowup.SoundProfileStageInputWidening
import ChaplyginBlowup.SoundProfileOscillatoryStageCompletion
import ChaplyginBlowup.SoundProfileSplitFamilyUpdate
import ChaplyginBlowup.SoundProfileLongitudinalCoefficients
import ChaplyginBlowup.SoundProfileStepReflection
import ChaplyginBlowup.SoundProfileAcousticRemainderAngle

/-! Complete the mean, transverse and longitudinal parts of one finite
profile recursion step on the same exact background and physical cylinder. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz EulerLinearDuhamel

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 130000000 in
theorem exists_actualFiniteProfileStep_with_all_costs_and_reflection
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
        ∀ {n q : ℕ}, 2 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space)
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (ell slong : SpaceTime × ℝ → ℝ) (g : Trace T ℝ)
        (Hv Hb Hc Hi Cz : ℕ → ℝ) (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (f fθ : SpaceTime × ℝ → ℝ) {Ntot : ℕ} (_ : n < Ntot) {dSound : ℝ} (_ : 0 < dSound),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let direction := transverseLabelAngleAxis
        let Ω₀ := Si ×ˢ (univ : Set ℝ)
        let Dlabel := Ol ×ˢ (univ : Set ℝ)
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+Upr i z
        let V₀ := Function.update V n (Upr n)
        let Iprev := Finset.Icc 1 (n-1)
        let Icur := Finset.Icc 1 n
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let J (s : ℝ) (U : SoundProfile) (j m : ℕ) (t : I) :=
          profileSlabTimeWordJet direction s (profileSoundFibre U) j t m
        let d₀ := bLin+2
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        ClosedSlabFlowRegularity T X v' → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
        ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ slong Ω →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ i ∈ Icur, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ Iprev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ i ∈ Icur, ∀ (t : I) y, y ∉ K → ∀ β, Upr i ((t,X (t,y)),β) = 0) →
        (∀ z ∈ S, averageOf p (fun β => Upr n (z,β)) = 0) →
        (Upr n = fun z => (ell z • normal z.1,slong z)) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        ProfileTotalJetBound T v' (q-1) 0 A r Hv → ProfileTotalJetBound T normal q 0 A r Hb →
        ProfileTotalJetBound T c' q 0 A r Hc → ProfileTotalJetBound T inv (q-1) 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) q 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) q 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) q 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        (∀ z ∈ Si ×ˢ univ, V₀ 1 z = (f z • a₁ z.1,0)) →
        (∀ z ∈ Si ×ˢ univ, profileAngleDerivative (V₀ 1) z = (fθ z • a₁ z.1,0)) →
        (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (Si ×ˢ univ)) →
        (∀ j, 0 ≤ Cz j) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) q 0 A r Cz →
        (∀ j < q, 0 ≤ Bphase j) →
        (∀ j < q, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ i ∈ Iprev, ∀ (t : I) j, j ≤ q → ∀ m,
          let Jm := J 1 (M i ∘ Prod.fst) j m t
          let cap := Hm i j*weight (m+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ Icur, ∀ (t : I) j, j ≤ q+(if i=n then 1 else 0) → ∀ m,
          let Ju := J (amp t)⁻¹ (Upr i) j m t
          let cap := Hu i j*weight (m+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ∃ (G Mn : SpaceTime → SoundState) (Rold : SoundProfile)
          (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space) (Rnew : SoundProfile)
          (DM AM DK AK rK DP AP rP : ℝ),
          let P (z : SpaceTime × ℝ) := longitudinalProfile p (c' z.1) (normal z.1) (fun β => Rnew (z.1,β)) z.2
          let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
          let Unew := Upr n+B
          let Mnext := Function.update (Function.update M n Mn) (n+1) 0
          let Unext := Function.update (Function.update Upr n Unew) (n+1) P
          let Vnext (i : ℕ) (z : SpaceTime × ℝ) := Mnext i z.1+Unext i z
          let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
            (⟪normal z.1,(Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
          let meanBudget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc
            (closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu) aWt bLin dHigh q
          let Hm₁ := Function.update Hm n (fun _ => DM)
          let transverseBudget := closedTransverseProfileArrayBudget Cgraph Cmix Cslow Ctransport Cforce T (s:ℝ)
            aWt R Δ Jdet dY AM r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop ‖R₀.toContinuousLinearMap‖
            q n Hv Hb Hc Hi Hm₁ Hu
          let CV (i j : ℕ) := Hm₁ i j+Peak*Hu i j
          let Lsrc := closedAcousticInputUniformWordCap n q Cz Hb CV Hm₁ Hu (Hu n) (fun _ => DK)
          let soundBudget := closedLongitudinalStepArrayBudget Csound (max AM AK) (max (2*r) rK) θ H
            dSound (∑ j ∈ range (q+1), Hc j) (∑ j ∈ range (q+1), Hb j) Lsrc Lsrc m₀
          0 ≤ DM ∧ A ≤ AM ∧ 0 ≤ DK ∧ 0 ≤ AK ∧ 1 ≤ rK ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
          DM = meanBudget.1 ∧ AM = meanBudget.2 ∧ DP = soundBudget.1 ∧ rP = soundBudget.2 ∧
          AP = max AM AK+θ*(1+max AM AK) ∧
          DK = transverseBudget.1 ∧ AK = transverseBudget.2.1 ∧ rK = transverseBudget.2.2 ∧
          ((2*((q:ℝ)+1))*θ ≤ 1 → 1+AK ≤ ((q:ℝ)+1)*((1+AM)*Real.exp 1)) ∧
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          ContDiffOn ℝ ∞ Rold Ω ∧ EqOn Rold (fun z =>
            profileLinearized old (fun w => Mn w.1+Upr n w) z+profileKnownForce n (normal z.1) V₀ z+
              (⟪normal z.1,(Mn z.1+Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)) Ω₀ ∧
          ContDiffOn ℝ ∞ κ Ω ∧
          (∀ x ∈ Dlabel, (0 < (s:ℝ) → totalTimeIntegral s.property.1
            (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
          (∀ x ∈ Dlabel, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
          (∀ z ∈ S, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
          (∀ z ∈ Ω, ⟪normal z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
          (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
            materialDerivative v' (fun x => κ (x,β)) z =
              amplitudeRhs (velocityJacobian v' z) (normal z) (κ (z,β))-phaseTransverse (normal z) (Rold (z,β)).fst) ∧
          ContDiffOn ℝ ∞ Rnew Ω ∧ EqOn Rnew (fun z => Rold z+closedProfileSlowLinearization T old B z) Ω ∧
          ContDiffOn ℝ ∞ Unew Ω ∧
          (∀ z ∈ S, Function.Periodic (fun β => Unew (z,β)) p ∧ averageOf p (fun β => Unew (z,β)) = 0) ∧
          (∀ (t : I) y, y ∉ K → ∀ β, Unew ((t,X (t,y)),β) = 0) ∧
          ContDiffOn ℝ ∞ P Ω ∧ (∀ (t : I) y, y ∉ K → ∀ β, P ((t,X (t,y)),β) = 0) ∧
          (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
            ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • normal z) ∧
              (-c' z) • soundExchange (normal z) (deriv (fun η => P (z,η)) β)+Rnew (z,β) = 0) ∧
          (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 Ω₀) ∧
          ((∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) →
            (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) →
            (∀ (t : I) y, X (t,-y) = -X (t,y)) → (∀ y ∈ K, -y ∈ K) →
            (∀ i ∈ Icur, ∀ w ∈ Ω, V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w)) →
            (∀ z ∈ S, G (soundSpaceReflect z) = soundStateReflect (G z)) ∧
            (∀ z ∈ S, Mn (soundSpaceReflect z) = soundStateReflect (Mn z)) ∧
            (∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w) ∧
            (∀ w ∈ Ω, Unew (soundProfileInputReflect w) = soundStateReflect (Unew w)) ∧
            (∀ w ∈ Ω, P (soundProfileInputReflect w) = soundStateReflect (P w))) ∧
          ∀ (t : I) j, j ≤ q → ∀ m,
            let Jm := J 1 (Mn ∘ Prod.fst) j m t
            let Ju := J (amp t)⁻¹ Unew j m t
            let Jp := J (amp t)⁻¹ P j m t
            let Jk := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ DM*weight (m+j) AM r ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ DM*weight (m+j) AM r ∧
            MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Jk 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jk 2 (profileCylinderMeasure aWt R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jk ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jk ∞ (profileCylinderMeasure 0 R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jp 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jp 2 (profileCylinderMeasure aWt R) ≤ DP*weight (m+j) AP rP ∧
            MemLp Jp ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jp ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,hMStage⟩ := exists_actualProfileMeanStep_of_precedingProfiles_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  obtain ⟨Cgraph,Cmix,Cslow,Ctransport,Cforce,Csound,hCgraph,hCmix,hCslow,hCtransport,hCforce,hCsound,hKStage⟩ :=
    exists_actual_transverseAcousticProfileStep_with_cost_and_reflection
  refine ⟨ε,C,Cs,Cd,Ce,Csound,Cgraph,Cmix,Cslow,Ctransport,Cforce,dHigh,hε,hC,hCs,hCd,hCe,hCsound,
    hCgraph,hCmix,hCslow,hCtransport,hCforce,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr Bphase Hm Hu
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ Ntot hNtot dSound hdSound
    p Ω direction Ω₀ Dlabel R₀ e grad old V V₀ Iprev Icur inv Kjet amp J d₀ Z
    hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
    hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
    hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
    hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  have hAmp (t : I) : 0 < amp t ∧ amp t ≤ Peak := ⟨mul_pos hα (hg t),hPeakAmp t⟩
  have hSrc := hMStage hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
    hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
    hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
    hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak hn hq normal M Upr amp Bphase Hm Hu
    hNormal hAmp hOsc hPrev hBphase hProfPos hBjet
    (fun i hi j hj t m => hMeanJet i hi t j hj.le m)
    (fun i hi j hj t m => hOscJet i hi t j (hj.le.trans (Nat.le_add_right _ _)) m) hBgHigh hZ
  let Force (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
    (⟪normal z.1,(Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
  let meanBudget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc
    (closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu) aWt bLin dHigh q
  have hMdata : ∃ (DM AM : ℝ), DM = meanBudget.1 ∧ AM = meanBudget.2 ∧
      0 ≤ DM ∧ A ≤ AM ∧ ∃ G Mn : SpaceTime → SoundState,
      let M₁ := Function.update M n Mn
      let V₁ (i : ℕ) (z : SpaceTime × ℝ) := M₁ i z.1+Upr i z
      ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => Force (z,β))) Si ∧
      ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧ (∀ i, i ≠ n → M₁ i = M i) ∧
      Function.update V₁ n (Upr n) = V₀ ∧
      (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
        soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
      (∀ z ∈ Si, soundJetResidual (old z) (fderiv ℝ (M₁ n) z)+
        soundSpaceOperator (M₁ n z) (fderiv ℝ old z) = -averageOf p (fun β => Force (z,β))) ∧
      (∀ (_ : ∀ t ∈ I, ∀ x, c t (-x) = c t x),
        (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) →
        (∀ i ∈ Icur, ∀ w ∈ Ω, V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w)) →
        (∀ (t : I) x, G (t,-x) = soundStateReflect (G (t,x))) ∧
        ∀ (t : I) x, Mn (t,-x) = soundStateReflect (Mn (t,x))) ∧
      ∀ (t : I) j, j ≤ q → ∀ m,
        let Jm := J 1 (Mn ∘ Prod.fst) j m t
        let cap := DM*weight (m+j) AM r
        MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
        MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap ∧ ∀ x, ‖Jm x‖ ≤ cap :=
    ⟨meanBudget.1,meanBudget.2,rfl,rfl,hSrc⟩
  obtain ⟨DM,AM,hDMCost,hAMCost,hDM,hAM,G,Mn,hG,hGForce,hMn,hMn₀,hMeansSame,hProfileSame,hMnPDE,hMeanEq,hMeanReflect,hMnBounds⟩ := hMdata
  let M₁ := Function.update M n Mn
  let V₁ (i : ℕ) (z : SpaceTime × ℝ) := M₁ i z.1+Upr i z
  have hM₁n : M₁ n = Mn := Function.update_self _ _ _
  let V₀' := Function.update V₁ n (Upr n)
  have hV₀' : V₀' = V₀ := hProfileSame
  have hAM₀ := hA.trans hAM
  have hr₀' := zero_le_one.trans hr
  have hr₂ : r ≤ 2*r := by linarith only [hr]
  have hRw : 0 < R := (pow_pos (zero_lt_two.trans_le hPwt) 45).trans_le hR
  have htime : 0 < q := by omega
  have hMnBounds' (t : I) (j : ℕ) (hj : j ≤ q) (m : ℕ) :
      let Jm := J 1 (Mn ∘ Prod.fst) j m t
      let cap := DM*weight (m+j) AM (2*r)
      MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
      MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap := by
    obtain ⟨h₂,hb₂,h₀,hb₀,_⟩ := hMnBounds t j hj m
    have hpay := mul_le_mul_of_nonneg_left (weight_le_of_parameters (le_refl AM) hr₀' hr₂ (m+j)) hDM
    exact ⟨h₂,hb₂.trans hpay,h₀,hb₀.trans hpay⟩
  obtain ⟨hHm,hMSmooth,hMwords⟩ := profileMean_insert_closedWords hT hAM hr₀' hr₂ hDM M Mn Hm
    (fun i j => (hProfPos i j).1) hMn hPrev hMnBounds' hMeanJet
  let Hm₁ := Function.update Hm n (fun _ => DM)
  have hOscUp (i : ℕ) (hi : i ∈ Icur) (t : I) (j : ℕ) (hj : j ≤ q+(if i=n then 1 else 0)) (m : ℕ) :
      let Ju := J (amp t)⁻¹ (Upr i) j m t
      let cap := Hu i j*weight (m+j) AM (2*r)
      MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
      MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap := by
    obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hOscJet i hi t j hj m
    have hpay := mul_le_mul_of_nonneg_left (weight_le_of_parameters hAM hr₀' hr₂ (m+j)) (hProfPos i j).2
    exact ⟨h₂,hb₂.trans hpay,h₀,hb₀.trans hpay⟩
  have hDXpos' (t : I) (j : ℕ) (hj : 0 < j) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j AM ρpos :=
    (hDXpos t j hj x).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_parameters hAM (zero_le_one.trans hρpos) le_rfl j) hDpos)
  have hDY' (t : I) (j : ℕ) (hj : 0 < j) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => Y (t,y)) x‖ ≤ dY*weight j AM r :=
    (hDY t j hj x).trans (mul_le_mul_of_nonneg_left (weight_le_of_parameters hAM hr₀' le_rfl j) hdY)
  have hKjet (j : ℕ) : 0 ≤ Kjet j := mul_nonneg hH (profileTimeFactor_nonneg hL j)
  have hXY' (t : I) (x : Space) : Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x :=
    ⟨(hXY t t.property x).2,(hXY t t.property x).1⟩
  have hFirst' (z : SpaceTime × ℝ) (hz : z ∈ Ω₀) : V₀' 1 z = (f z • a₁ z.1,0) := by
    rw [hV₀']
    exact hFirst z hz
  have hFirstθ' (z : SpaceTime × ℝ) (hz : z ∈ Ω₀) : profileAngleDerivative (V₀' 1) z = (fθ z • a₁ z.1,0) := by
    rw [hV₀']
    exact hFirstθ z hz
  have hCancel' (j : ℕ) (hj : j < n) : EqOn (soundProfileCoefficient Ntot j old φ V₀') 0 Ω₀ := hV₀'.symm ▸ hCancel j hj
  have hMeanEq' (z : SpaceTime) (hz : z ∈ Si) :
      soundJetResidual (old z) (fderiv ℝ (M₁ n) z)+soundSpaceOperator (M₁ n z) (fderiv ℝ old z) =
        -averageOf p (fun β => profileKnownForce n (normal z) V₀' (z,β)+
          (⟪normal z,(Upr n (z,β)).fst⟫ • (profileAngleDerivative (V₀' 1) (z,β)).fst,0)) := by
    rw [hV₀']
    exact hMeanEq z hz
  obtain ⟨Rold,W,κ,Rnew,DP,AP,rP,hDκ,hAκ,hrκ,hDP,hAP,hrP,hDPCost,hrPCost,hAPCost,hAKCost,hRold,hRoldEq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,
      hκRate,hκReflect,hRnew,hRnewEq,hP,hPOff,hPAng,hCoeff,hBoth⟩ :=
    hKStage (w := aWt) (Rw := R) hT s hα hℓ ha hRw hdY hAM₀ hr hH hL hθ hθ₁ hρpos hDpos hPeak hKh hLv hJprop hGap
      q htime hn hOl hKclosed hBall hCover X Y v' normal c' hm₀ ell slong M₁ Upr g Hv Hb Hc Hi Hm₁ Hu a₁ φ f fθ Cz
      hFlowReg hXS hYS hvS hcS hNormal hell hslong hXY' hPhase hMom hVelHist hCurvHist
      (fun i hi => ⟨hMSmooth i hi,hOsc i hi⟩) hOscOff hUmean hUlong
      hMeanEq' hg hHist hProp hPeakAmp hNonzero hPos
      (fun i j => ⟨hHm i j,(hProfPos i j).2⟩)
      (hvJet.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => (hPos j).1))
      (hbJet.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => (hPos j).2.1))
      (hcJet.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => (hPos j).2.2.1))
      (hiJet.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => (hPos j).2.2.2))
      (fun i hi t j hj m => (hMwords i hi t j hj m).2.2.2.2) hOscUp hYDisp hYDet hDXpos' hXDisp hXDet hDY'
      (hKjetX.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => hKjet j))
      (hKjetY.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => hKjet j))
      (hKjetV.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => hKjet j))
      hNtot hdSound hSpeed hφ hGrad hTransport hOrth hFirst' hFirstθ' hCancel' hCz
      (hZjet.mono_weight hAM hr₀' le_rfl le_rfl (fun j _ => hCz j))
  let P (w : SpaceTime × ℝ) := longitudinalProfile p (c' w.1) (normal w.1) (fun β => Rnew (w.1,β)) w.2
  let Kvel (w : SpaceTime × ℝ) : SoundState := (κ w,0)
  let Unew := Upr n+Kvel
  have hnI : n ∈ Icur := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hκOnly (t : I) (j : ℕ) (hj : j ≤ q) (m : ℕ) := hBoth t j hj m
  obtain ⟨hUnew,hUnewAng,hUnewOff,hUnewBounds⟩ := soundProfile_completedOscillation_of_transverse hT hr₀'
    (zero_le_one.trans hrκ) hDκ X K (Upr n) κ q (Hu n) amp (hOsc n hnI).1 hκ
    (fun z hz => ⟨(hOsc n hnI).2 z hz,hUmean z hz⟩) hκAng (hOscOff n hnI) hκOff
    (fun j _ => (hProfPos n j).2) (fun t j hj => hOscJet n hnI t j (hj.trans (Nat.le_add_right _ _)))
    (fun t j hj m => ⟨(hκOnly t j hj m).1,(hκOnly t j hj m).2.1,(hκOnly t j hj m).2.2.1,(hκOnly t j hj m).2.2.2.1⟩)
  have hPSupport (t : I) (y : Space) (hy : y ∉ K) (β : ℝ) : P ((t,X (t,y)),β) = 0 :=
    hPOff _ ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩ (by rw [(hXY' t y).1]; exact hy)
  have hSplit := splitSoundProfileFamily_update_eq n M Upr Mn Kvel P
  let Mnext := Function.update (Function.update M n Mn) (n+1) 0
  let Unext := Function.update (Function.update Upr n Unew) (n+1) P
  let Vnext (i : ℕ) (z : SpaceTime × ℝ) := Mnext i z.1+Unext i z
  have hEqV (i : ℕ) (hi : i ≤ n) : EqOn (soundProfileCoefficient Ntot i old φ Vnext) 0 Ω₀ := by
    have hSame : Vnext = Function.update (Function.update V₀ n (fun z => (Mn z.1+Upr n z)+Kvel z)) (n+1) P :=
      hSplit.symm
    rw [hSame]
    have hh := hCoeff i hi
    change EqOn (soundProfileCoefficient Ntot i old φ
      (Function.update (Function.update V₀' n (fun z => (M₁ n z.1+Upr n z)+Kvel z)) (n+1) P)) 0 Ω₀ at hh
    rw [hV₀',hM₁n] at hh
    exact hh
  have hRExact : EqOn Rold (fun z =>
      profileLinearized old (fun w => Mn w.1+Upr n w) z+profileKnownForce n (normal z.1) V₀ z+
        (⟪normal z.1,(Mn z.1+Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)) Ω₀ := by
    intro z hz
    have h := hRoldEq hz
    change Rold z = profileLinearized old (V₁ n) z+profileKnownForce n (normal z.1) V₀' z+
      (⟪normal z.1,(V₁ n z).fst⟫ • (profileAngleDerivative (V₀' 1) z).fst,0) at h
    rw [hV₀'] at h
    have hVn : V₁ n = fun w => Mn w.1+Upr n w := by
      funext w
      change M₁ n w.1+Upr n w = _
      rw [hM₁n]
    rw [hVn] at h
    exact h
  refine ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,_,_,_,DP,AP,rP,hDM,hAM,hDκ,hAκ,hrκ,
    hDP,hAP,hrP,hDMCost,hAMCost,hDPCost,hrPCost,hAPCost,rfl,rfl,rfl,hAKCost,hG,hGForce,hMn,hMn₀,hMnPDE,hRold,hRExact,hκ,hWindow,hFrame,hκAng,hκOrth,
    hκOff,hκRate,hRnew,hRnewEq,hUnew,hUnewAng,hUnewOff,hP,hPSupport,hPAng,hEqV,?_,?_⟩
  · intro hParent hNormalEven hXOdd hKNeg hVParity
    have hcEven (t : ℝ) (ht : t ∈ I) (x : Space) : c t (-x) = c t x := by
      have h := congrArg Prod.snd (hParent (t,x) ⟨ht,mem_univ _⟩)
      simpa only [old,c',Function.uncurry_apply_pair,soundSpaceReflect_apply,soundStateReflect_apply] using h
    have hvOdd (t : I) (x : Space) : v' (t,-x) = -v' (t,x) := by
      have h := congrArg Prod.fst (hParent (t,x) ⟨t.property,mem_univ _⟩)
      simpa only [old,soundSpaceReflect_apply,soundStateReflect_apply] using h
    obtain ⟨hGRef,hMnRef⟩ := hMeanReflect hcEven hNormalEven hVParity
    have hGsym (z : SpaceTime) (hz : z ∈ S) : G (soundSpaceReflect z) = soundStateReflect (G z) :=
      hGRef ⟨z.1,hz.1⟩ z.2
    have hMsym (z : SpaceTime) (hz : z ∈ S) : Mn (soundSpaceReflect z) = soundStateReflect (Mn z) :=
      hMnRef ⟨z.1,hz.1⟩ z.2
    have hV₀self : V₀ n = Upr n := Function.update_self _ _ _
    have hUsym (w : SpaceTime × ℝ) (hw : w ∈ Ω) : Upr n (soundProfileInputReflect w) = soundStateReflect (Upr n w) := by
      have h := hVParity n hnI w hw
      rw [hV₀self] at h
      exact h
    have hV₀smooth (i : ℕ) (hi : i ∈ Icur) : ContDiffOn ℝ ∞ (V₀ i) Ω := by
      by_cases h : i=n
      · subst i
        rw [hV₀self]
        exact (hOsc n hi).1
      · rw [show V₀ i = (fun z => M i z.1+Upr i z) from Function.update_of_ne h _ _]
        obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
        have hip : i ∈ Iprev := Finset.mem_Icc.mpr ⟨hlo,by omega⟩
        exact ((hPrev i hip).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hOsc i hi).1
    let Wₙ (z : SpaceTime × ℝ) := Mn z.1+Upr n z
    have hWs : ContDiffOn ℝ ∞ Wₙ Ω := (hMn.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add (hOsc n hnI).1
    have hWsym (z : SpaceTime × ℝ) (hz : z ∈ Ω) : Wₙ (soundProfileInputReflect z) = soundStateReflect (Wₙ z) := by
      change Mn (soundSpaceReflect z.1)+Upr n (soundProfileInputReflect z) = soundStateReflect (Mn z.1+Upr n z)
      rw [hMsym z.1 hz.1,hUsym z hz,map_add]
    have hRsym := closedProfileRemainder_reflect_on_closedSlab hT hn old normal V₀ Wₙ Wₙ Rold (hvS.prodMk hcS)
      hParent hNormalEven (fun i hi => ⟨hV₀smooth i hi,hVParity i hi⟩) hRold hWs hWsym hWsym hRExact
    have hκsym := hκReflect hXOdd hvOdd hNormalEven hKNeg hRsym
    have hNewAngles := (closedAcousticRemainder_angle_and_support_of_equation (p := p) c' normal Y K P Rnew hP
      (fun z hz => (hPAng z hz).1) hPOff (fun z hz β => ((hPAng z hz).2.2 β).2)).1
    have hp : 0 < p := by dsimp only [p]; positivity
    obtain ⟨_,hPsym⟩ := closedLongitudinalProfile_reflect_of_actualTransverse hT hp old normal c' Rold Rnew κ
      (hvS.prodMk hcS) hParent (fun z hz => ⟨hcEven z.1 hz.1 z.2,hNormalEven z hz⟩)
      hRnew hκ hRsym hκsym hRnewEq hNewAngles
    refine ⟨hGsym,hMsym,hκsym,?_,hPsym⟩
    intro z hz
    change Upr n (soundProfileInputReflect z)+(κ (soundProfileInputReflect z),0) =
      soundStateReflect (Upr n z+(κ z,0))
    rw [hUsym z hz,hκsym z hz,map_add]
    rfl
  · intro t j hj m
    obtain ⟨hm₂,hmb₂,hm₀,hmb₀,_⟩ := hMnBounds t j hj m
    obtain ⟨hu₂,hub₂,hu₀,hub₀⟩ := hUnewBounds t j hj m
    exact ⟨hm₂,hmb₂,hm₀,hmb₀,hu₂,hub₂,hu₀,hub₀,hBoth t j hj m⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 130000000 in
theorem exists_actualFiniteProfileStep_with_cost_and_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce Csound : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧ 0 < Csound ∧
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
        ∀ {n q : ℕ}, 2 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space)
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (ell slong : SpaceTime × ℝ → ℝ) (g : Trace T ℝ)
        (Hv Hb Hc Hi Cz : ℕ → ℝ) (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (f fθ : SpaceTime × ℝ → ℝ) {Ntot : ℕ} (_ : n < Ntot) {dSound : ℝ} (_ : 0 < dSound),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let direction := transverseLabelAngleAxis
        let Ω₀ := Si ×ˢ (univ : Set ℝ)
        let Dlabel := Ol ×ˢ (univ : Set ℝ)
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+Upr i z
        let V₀ := Function.update V n (Upr n)
        let Iprev := Finset.Icc 1 (n-1)
        let Icur := Finset.Icc 1 n
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let J (s : ℝ) (U : SoundProfile) (j m : ℕ) (t : I) :=
          profileSlabTimeWordJet direction s (profileSoundFibre U) j t m
        let d₀ := bLin+2
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        ClosedSlabFlowRegularity T X v' → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
        ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ slong Ω →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ i ∈ Icur, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ Iprev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ i ∈ Icur, ∀ (t : I) y, y ∉ K → ∀ β, Upr i ((t,X (t,y)),β) = 0) →
        (∀ z ∈ S, averageOf p (fun β => Upr n (z,β)) = 0) →
        (Upr n = fun z => (ell z • normal z.1,slong z)) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        ProfileTotalJetBound T v' (q-1) 0 A r Hv → ProfileTotalJetBound T normal q 0 A r Hb →
        ProfileTotalJetBound T c' q 0 A r Hc → ProfileTotalJetBound T inv (q-1) 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) q 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) q 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) q 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        (∀ z ∈ Si ×ˢ univ, V₀ 1 z = (f z • a₁ z.1,0)) →
        (∀ z ∈ Si ×ˢ univ, profileAngleDerivative (V₀ 1) z = (fθ z • a₁ z.1,0)) →
        (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (Si ×ˢ univ)) →
        (∀ j, 0 ≤ Cz j) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) q 0 A r Cz →
        (∀ j < q, 0 ≤ Bphase j) →
        (∀ j < q, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ i ∈ Iprev, ∀ (t : I) j, j ≤ q → ∀ m,
          let Jm := J 1 (M i ∘ Prod.fst) j m t
          let cap := Hm i j*weight (m+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ Icur, ∀ (t : I) j, j ≤ q+(if i=n then 1 else 0) → ∀ m,
          let Ju := J (amp t)⁻¹ (Upr i) j m t
          let cap := Hu i j*weight (m+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ∃ (G Mn : SpaceTime → SoundState) (Rold : SoundProfile)
          (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space) (Rnew : SoundProfile)
          (DM AM DK AK rK DP AP rP : ℝ),
          let P (z : SpaceTime × ℝ) := longitudinalProfile p (c' z.1) (normal z.1) (fun β => Rnew (z.1,β)) z.2
          let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
          let Unew := Upr n+B
          let Mnext := Function.update (Function.update M n Mn) (n+1) 0
          let Unext := Function.update (Function.update Upr n Unew) (n+1) P
          let Vnext (i : ℕ) (z : SpaceTime × ℝ) := Mnext i z.1+Unext i z
          let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
            (⟪normal z.1,(Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
          let meanBudget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc
            (closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu) aWt bLin dHigh q
          let Hm₁ := Function.update Hm n (fun _ => DM)
          let CV (i j : ℕ) := Hm₁ i j+Peak*Hu i j
          let Lsrc := closedAcousticInputUniformWordCap n q Cz Hb CV Hm₁ Hu (Hu n) (fun _ => DK)
          let soundBudget := closedLongitudinalStepArrayBudget Csound (max AM AK) (max (2*r) rK) θ H
            dSound (∑ j ∈ range (q+1), Hc j) (∑ j ∈ range (q+1), Hb j) Lsrc Lsrc m₀
          0 ≤ DM ∧ A ≤ AM ∧ 0 ≤ DK ∧ 0 ≤ AK ∧ 1 ≤ rK ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
          DM = meanBudget.1 ∧ AM = meanBudget.2 ∧ DP = soundBudget.1 ∧ rP = soundBudget.2 ∧
          AP = max AM AK+θ*(1+max AM AK) ∧
          ((2*((q:ℝ)+1))*θ ≤ 1 → 1+AK ≤ ((q:ℝ)+1)*((1+AM)*Real.exp 1)) ∧
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          ContDiffOn ℝ ∞ Rold Ω ∧ EqOn Rold (fun z =>
            profileLinearized old (fun w => Mn w.1+Upr n w) z+profileKnownForce n (normal z.1) V₀ z+
              (⟪normal z.1,(Mn z.1+Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)) Ω₀ ∧
          ContDiffOn ℝ ∞ κ Ω ∧
          (∀ x ∈ Dlabel, (0 < (s:ℝ) → totalTimeIntegral s.property.1
            (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
          (∀ x ∈ Dlabel, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
          (∀ z ∈ S, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
          (∀ z ∈ Ω, ⟪normal z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
          (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
            materialDerivative v' (fun x => κ (x,β)) z =
              amplitudeRhs (velocityJacobian v' z) (normal z) (κ (z,β))-phaseTransverse (normal z) (Rold (z,β)).fst) ∧
          ContDiffOn ℝ ∞ Rnew Ω ∧ EqOn Rnew (fun z => Rold z+closedProfileSlowLinearization T old B z) Ω ∧
          ContDiffOn ℝ ∞ Unew Ω ∧
          (∀ z ∈ S, Function.Periodic (fun β => Unew (z,β)) p ∧ averageOf p (fun β => Unew (z,β)) = 0) ∧
          (∀ (t : I) y, y ∉ K → ∀ β, Unew ((t,X (t,y)),β) = 0) ∧
          ContDiffOn ℝ ∞ P Ω ∧ (∀ (t : I) y, y ∉ K → ∀ β, P ((t,X (t,y)),β) = 0) ∧
          (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
            ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • normal z) ∧
              (-c' z) • soundExchange (normal z) (deriv (fun η => P (z,η)) β)+Rnew (z,β) = 0) ∧
          (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 Ω₀) ∧
          ((∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) →
            (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) →
            (∀ (t : I) y, X (t,-y) = -X (t,y)) → (∀ y ∈ K, -y ∈ K) →
            (∀ i ∈ Icur, ∀ w ∈ Ω, V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w)) →
            (∀ z ∈ S, G (soundSpaceReflect z) = soundStateReflect (G z)) ∧
            (∀ z ∈ S, Mn (soundSpaceReflect z) = soundStateReflect (Mn z)) ∧
            (∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w) ∧
            (∀ w ∈ Ω, Unew (soundProfileInputReflect w) = soundStateReflect (Unew w)) ∧
            (∀ w ∈ Ω, P (soundProfileInputReflect w) = soundStateReflect (P w))) ∧
          ∀ (t : I) j, j ≤ q → ∀ m,
            let Jm := J 1 (Mn ∘ Prod.fst) j m t
            let Ju := J (amp t)⁻¹ Unew j m t
            let Jp := J (amp t)⁻¹ P j m t
            let Jk := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ DM*weight (m+j) AM r ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ DM*weight (m+j) AM r ∧
            MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Jk 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jk 2 (profileCylinderMeasure aWt R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jk ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jk ∞ (profileCylinderMeasure 0 R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jp 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jp 2 (profileCylinderMeasure aWt R) ≤ DP*weight (m+j) AP rP ∧
            MemLp Jp ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jp ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨ε,C,Cs,Cd,Ce,Csound,_,_,_,_,_,dHigh,hε,hC,hCs,hCd,hCe,hCsound,_,_,_,_,_,hBuild⟩ := exists_actualFiniteProfileStep_with_all_costs_and_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,Csound,dHigh,hε,hC,hCs,hCd,hCe,hCsound,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr Bphase Hm Hu
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ Ntot hNtot dSound hdSound
    p Ω direction Ω₀ Dlabel R₀ e grad old V V₀ Iprev Icur inv Kjet amp J d₀ Z
    hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
    hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
    hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
    hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  obtain ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
      hDMCost,hAMCost,hDPCost,hrPCost,hAPCost,_,_,_,hAKCost,hData⟩ :=
    hBuild hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak hn hq normal M Upr Bphase Hm Hu
      s hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap hOl hKclosed hBall hCover hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ hNtot hdSound
      hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
      hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
      hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
      hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  exact ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
    hDMCost,hAMCost,hDPCost,hrPCost,hAPCost,hAKCost,hData⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 130000000 in
theorem exists_actualFiniteProfileStep_with_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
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
        ∀ {n q : ℕ}, 2 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space)
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (ell slong : SpaceTime × ℝ → ℝ) (g : Trace T ℝ)
        (Hv Hb Hc Hi Cz : ℕ → ℝ) (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (f fθ : SpaceTime × ℝ → ℝ) {Ntot : ℕ} (_ : n < Ntot) {dSound : ℝ} (_ : 0 < dSound),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let direction := transverseLabelAngleAxis
        let Ω₀ := Si ×ˢ (univ : Set ℝ)
        let Dlabel := Ol ×ˢ (univ : Set ℝ)
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+Upr i z
        let V₀ := Function.update V n (Upr n)
        let Iprev := Finset.Icc 1 (n-1)
        let Icur := Finset.Icc 1 n
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let J (s : ℝ) (U : SoundProfile) (j m : ℕ) (t : I) :=
          profileSlabTimeWordJet direction s (profileSoundFibre U) j t m
        let d₀ := bLin+2
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        ClosedSlabFlowRegularity T X v' → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
        ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ slong Ω →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ i ∈ Icur, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ Iprev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ i ∈ Icur, ∀ (t : I) y, y ∉ K → ∀ β, Upr i ((t,X (t,y)),β) = 0) →
        (∀ z ∈ S, averageOf p (fun β => Upr n (z,β)) = 0) →
        (Upr n = fun z => (ell z • normal z.1,slong z)) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        ProfileTotalJetBound T v' (q-1) 0 A r Hv → ProfileTotalJetBound T normal q 0 A r Hb →
        ProfileTotalJetBound T c' q 0 A r Hc → ProfileTotalJetBound T inv (q-1) 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) q 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) q 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) q 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        (∀ z ∈ Si ×ˢ univ, V₀ 1 z = (f z • a₁ z.1,0)) →
        (∀ z ∈ Si ×ˢ univ, profileAngleDerivative (V₀ 1) z = (fθ z • a₁ z.1,0)) →
        (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (Si ×ˢ univ)) →
        (∀ j, 0 ≤ Cz j) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) q 0 A r Cz →
        (∀ j < q, 0 ≤ Bphase j) →
        (∀ j < q, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ i ∈ Iprev, ∀ (t : I) j, j ≤ q → ∀ m,
          let Jm := J 1 (M i ∘ Prod.fst) j m t
          let cap := Hm i j*weight (m+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ Icur, ∀ (t : I) j, j ≤ q+(if i=n then 1 else 0) → ∀ m,
          let Ju := J (amp t)⁻¹ (Upr i) j m t
          let cap := Hu i j*weight (m+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ∃ (G Mn : SpaceTime → SoundState) (Rold : SoundProfile)
          (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space) (Rnew : SoundProfile)
          (DM AM DK AK rK DP AP rP : ℝ),
          let P (z : SpaceTime × ℝ) := longitudinalProfile p (c' z.1) (normal z.1) (fun β => Rnew (z.1,β)) z.2
          let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
          let Unew := Upr n+B
          let Mnext := Function.update (Function.update M n Mn) (n+1) 0
          let Unext := Function.update (Function.update Upr n Unew) (n+1) P
          let Vnext (i : ℕ) (z : SpaceTime × ℝ) := Mnext i z.1+Unext i z
          let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
            (⟪normal z.1,(Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
          0 ≤ DM ∧ A ≤ AM ∧ 0 ≤ DK ∧ 0 ≤ AK ∧ 1 ≤ rK ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          ContDiffOn ℝ ∞ Rold Ω ∧ EqOn Rold (fun z =>
            profileLinearized old (fun w => Mn w.1+Upr n w) z+profileKnownForce n (normal z.1) V₀ z+
              (⟪normal z.1,(Mn z.1+Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)) Ω₀ ∧
          ContDiffOn ℝ ∞ κ Ω ∧
          (∀ x ∈ Dlabel, (0 < (s:ℝ) → totalTimeIntegral s.property.1
            (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
          (∀ x ∈ Dlabel, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
          (∀ z ∈ S, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
          (∀ z ∈ Ω, ⟪normal z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
          (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
            materialDerivative v' (fun x => κ (x,β)) z =
              amplitudeRhs (velocityJacobian v' z) (normal z) (κ (z,β))-phaseTransverse (normal z) (Rold (z,β)).fst) ∧
          ContDiffOn ℝ ∞ Rnew Ω ∧ EqOn Rnew (fun z => Rold z+closedProfileSlowLinearization T old B z) Ω ∧
          ContDiffOn ℝ ∞ Unew Ω ∧
          (∀ z ∈ S, Function.Periodic (fun β => Unew (z,β)) p ∧ averageOf p (fun β => Unew (z,β)) = 0) ∧
          (∀ (t : I) y, y ∉ K → ∀ β, Unew ((t,X (t,y)),β) = 0) ∧
          ContDiffOn ℝ ∞ P Ω ∧ (∀ (t : I) y, y ∉ K → ∀ β, P ((t,X (t,y)),β) = 0) ∧
          (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
            ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • normal z) ∧
              (-c' z) • soundExchange (normal z) (deriv (fun η => P (z,η)) β)+Rnew (z,β) = 0) ∧
          (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 Ω₀) ∧
          ((∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) →
            (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) →
            (∀ (t : I) y, X (t,-y) = -X (t,y)) → (∀ y ∈ K, -y ∈ K) →
            (∀ i ∈ Icur, ∀ w ∈ Ω, V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w)) →
            (∀ z ∈ S, G (soundSpaceReflect z) = soundStateReflect (G z)) ∧
            (∀ z ∈ S, Mn (soundSpaceReflect z) = soundStateReflect (Mn z)) ∧
            (∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w) ∧
            (∀ w ∈ Ω, Unew (soundProfileInputReflect w) = soundStateReflect (Unew w)) ∧
            (∀ w ∈ Ω, P (soundProfileInputReflect w) = soundStateReflect (P w))) ∧
          ∀ (t : I) j, j ≤ q → ∀ m,
            let Jm := J 1 (Mn ∘ Prod.fst) j m t
            let Ju := J (amp t)⁻¹ Unew j m t
            let Jp := J (amp t)⁻¹ P j m t
            let Jk := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ DM*weight (m+j) AM r ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ DM*weight (m+j) AM r ∧
            MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Jk 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jk 2 (profileCylinderMeasure aWt R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jk ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jk ∞ (profileCylinderMeasure 0 R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jp 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jp 2 (profileCylinderMeasure aWt R) ≤ DP*weight (m+j) AP rP ∧
            MemLp Jp ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jp ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨ε,C,Cs,Cd,Ce,_,_,hε,hC,hCs,hCd,hCe,_,hBuild⟩ := exists_actualFiniteProfileStep_with_cost_and_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr Bphase Hm Hu
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ Ntot hNtot dSound hdSound
    p Ω direction Ω₀ Dlabel R₀ e grad old V V₀ Iprev Icur inv Kjet amp J d₀ Z
    hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
    hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
    hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
    hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  obtain ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
      _,_,_,_,_,_,hData⟩ :=
    hBuild hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak hn hq normal M Upr Bphase Hm Hu
      s hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap hOl hKclosed hBall hCover hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ hNtot hdSound
      hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
      hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
      hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
      hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  exact ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,hData⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 130000000 in
theorem exists_actualFiniteProfileStep
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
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
        ∀ {n q : ℕ}, 2 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space)
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (ell slong : SpaceTime × ℝ → ℝ) (g : Trace T ℝ)
        (Hv Hb Hc Hi Cz : ℕ → ℝ) (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (f fθ : SpaceTime × ℝ → ℝ) {Ntot : ℕ} (_ : n < Ntot) {dSound : ℝ} (_ : 0 < dSound),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let direction := transverseLabelAngleAxis
        let Ω₀ := Si ×ˢ (univ : Set ℝ)
        let Dlabel := Ol ×ˢ (univ : Set ℝ)
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+Upr i z
        let V₀ := Function.update V n (Upr n)
        let Iprev := Finset.Icc 1 (n-1)
        let Icur := Finset.Icc 1 n
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let J (s : ℝ) (U : SoundProfile) (j m : ℕ) (t : I) :=
          profileSlabTimeWordJet direction s (profileSoundFibre U) j t m
        let d₀ := bLin+2
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        ClosedSlabFlowRegularity T X v' → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
        ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ slong Ω →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ i ∈ Icur, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ Iprev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ i ∈ Icur, ∀ (t : I) y, y ∉ K → ∀ β, Upr i ((t,X (t,y)),β) = 0) →
        (∀ z ∈ S, averageOf p (fun β => Upr n (z,β)) = 0) →
        (Upr n = fun z => (ell z • normal z.1,slong z)) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        ProfileTotalJetBound T v' (q-1) 0 A r Hv → ProfileTotalJetBound T normal q 0 A r Hb →
        ProfileTotalJetBound T c' q 0 A r Hc → ProfileTotalJetBound T inv (q-1) 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) q 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) q 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) q 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        (∀ z ∈ Si ×ˢ univ, V₀ 1 z = (f z • a₁ z.1,0)) →
        (∀ z ∈ Si ×ˢ univ, profileAngleDerivative (V₀ 1) z = (fθ z • a₁ z.1,0)) →
        (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (Si ×ˢ univ)) →
        (∀ j, 0 ≤ Cz j) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) q 0 A r Cz →
        (∀ j < q, 0 ≤ Bphase j) →
        (∀ j < q, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ i ∈ Iprev, ∀ (t : I) j, j ≤ q → ∀ m,
          let Jm := J 1 (M i ∘ Prod.fst) j m t
          let cap := Hm i j*weight (m+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ Icur, ∀ (t : I) j, j ≤ q+(if i=n then 1 else 0) → ∀ m,
          let Ju := J (amp t)⁻¹ (Upr i) j m t
          let cap := Hu i j*weight (m+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ∃ (G Mn : SpaceTime → SoundState) (Rold : SoundProfile)
          (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space) (Rnew : SoundProfile)
          (DM AM DK AK rK DP AP rP : ℝ),
          let P (z : SpaceTime × ℝ) := longitudinalProfile p (c' z.1) (normal z.1) (fun β => Rnew (z.1,β)) z.2
          let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
          let Unew := Upr n+B
          let Mnext := Function.update (Function.update M n Mn) (n+1) 0
          let Unext := Function.update (Function.update Upr n Unew) (n+1) P
          let Vnext (i : ℕ) (z : SpaceTime × ℝ) := Mnext i z.1+Unext i z
          let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
            (⟪normal z.1,(Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
          0 ≤ DM ∧ A ≤ AM ∧ 0 ≤ DK ∧ 0 ≤ AK ∧ 1 ≤ rK ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          ContDiffOn ℝ ∞ Rold Ω ∧ EqOn Rold (fun z =>
            profileLinearized old (fun w => Mn w.1+Upr n w) z+profileKnownForce n (normal z.1) V₀ z+
              (⟪normal z.1,(Mn z.1+Upr n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)) Ω₀ ∧
          ContDiffOn ℝ ∞ κ Ω ∧
          (∀ x ∈ Dlabel, (0 < (s:ℝ) → totalTimeIntegral s.property.1
            (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
          (∀ x ∈ Dlabel, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
          (∀ z ∈ S, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
          (∀ z ∈ Ω, ⟪normal z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
          (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
            materialDerivative v' (fun x => κ (x,β)) z =
              amplitudeRhs (velocityJacobian v' z) (normal z) (κ (z,β))-phaseTransverse (normal z) (Rold (z,β)).fst) ∧
          ContDiffOn ℝ ∞ Rnew Ω ∧ EqOn Rnew (fun z => Rold z+closedProfileSlowLinearization T old B z) Ω ∧
          ContDiffOn ℝ ∞ Unew Ω ∧
          (∀ z ∈ S, Function.Periodic (fun β => Unew (z,β)) p ∧ averageOf p (fun β => Unew (z,β)) = 0) ∧
          (∀ (t : I) y, y ∉ K → ∀ β, Unew ((t,X (t,y)),β) = 0) ∧
          ContDiffOn ℝ ∞ P Ω ∧ (∀ (t : I) y, y ∉ K → ∀ β, P ((t,X (t,y)),β) = 0) ∧
          (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
            ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • normal z) ∧
              (-c' z) • soundExchange (normal z) (deriv (fun η => P (z,η)) β)+Rnew (z,β) = 0) ∧
          (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 Ω₀) ∧
          ∀ (t : I) j, j ≤ q → ∀ m,
            let Jm := J 1 (Mn ∘ Prod.fst) j m t
            let Ju := J (amp t)⁻¹ Unew j m t
            let Jp := J (amp t)⁻¹ P j m t
            let Jk := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ DM*weight (m+j) AM r ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ DM*weight (m+j) AM r ∧
            MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ (Hu n j+DK)*weight (m+j) (max A AK) (max r rK) ∧
            MemLp Jk 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jk 2 (profileCylinderMeasure aWt R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jk ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jk ∞ (profileCylinderMeasure 0 R) ≤ DK*weight (m+j) AK rK ∧
            MemLp Jp 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jp 2 (profileCylinderMeasure aWt R) ≤ DP*weight (m+j) AP rP ∧
            MemLp Jp ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jp ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,hBuild⟩ := exists_actualFiniteProfileStep_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,hε,hC,hCs,hCd,hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr Bphase Hm Hu
    s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ Ntot hNtot dSound hdSound
    p Ω direction Ω₀ Dlabel R₀ e grad old V V₀ Iprev Icur inv Kjet amp J d₀ Z
    hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
    hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
    hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
    hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  obtain ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
      hG,hGForce,hMn,hMn₀,hMeanRate,hRo,hRoEq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,hκRate,hRn,hRnEq,
      hUn,hUnAng,hUnOff,hPnext,hPnextOff,hPnextAng,hCancel,_,hBounds⟩ :=
    hBuild hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak hn hq normal M Upr Bphase Hm Hu
      s hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap hOl hKclosed hBall hCover hm₀ ell slong g Hv Hb Hc Hi Cz a₁ φ f fθ hNtot hdSound
      hFlowReg hXS hYS hNormal hell hslong hPhase hMom hVelHist hCurvHist hOsc hPrev hOscOff hUmean hUlong
      hg hHist hProp hPeakAmp hNonzero hPos hProfPos hvJet hbJet hcJet hiJet hYDisp hYDet hDXpos hXDisp hXDet hDY
      hKjetX hKjetY hKjetV hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hZjet
      hBphase hBjet hMeanJet hOscJet hBgHigh hZ
  exact ⟨G,Mn,Rold,W,κ,Rnew,DM,AM,DK,AK,rK,DP,AP,rP,hDM,hAM,hDK,hAK,hrK,hDP',hAP,hrP,
    hG,hGForce,hMn,hMn₀,hMeanRate,hRo,hRoEq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,hκRate,hRn,hRnEq,
    hUn,hUnAng,hUnOff,hPnext,hPnextOff,hPnextAng,hCancel,hBounds⟩

end ChaplyginBlowup.Acoustic
