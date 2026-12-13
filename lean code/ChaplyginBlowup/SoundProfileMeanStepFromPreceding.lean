import ChaplyginBlowup.SoundProfileMeanSourceWordCost
import ChaplyginBlowup.SoundProfileMeanArrayBudget
import ChaplyginBlowup.SoundProfileActualMeanStage
import ChaplyginBlowup.SoundProfileActualMeanFromNormalizedWords
import ChaplyginBlowup.SoundProfileMeanStageCylinderBounds
import ChaplyginBlowup.SeedProfileMeanSourceReflection

/-! Construct the mean slot directly from the preceding profiles and the
incoming acoustic profile by the closed-background right inverse. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 56000000 in
theorem exists_actualProfileMeanStep_of_precedingProfiles_with_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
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
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile) (amp : I → ℝ)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let dAxis := transverseLabelAngleAxis
        let lev := Finset.Icc 1 n
        let prev := Finset.Icc 1 (n-1)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V₀ := Function.update (fun i (z : SpaceTime × ℝ) => M i z.1+Upr i z) n (Upr n)
        let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
          (inner ℝ (normal z.1) (Upr n z).fst • (profileAngleDerivative (V₀ 1) z).fst,0)
        let J (s : ℝ) (V : SoundProfile) (j l : ℕ) (t : I) :=
          profileSlabTimeWordJet dAxis s (profileSoundFibre V) j t l
        let Csrc := closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        let d₀ := bLin+2
        let A₀ := max A 33
        let A₁ := A₀+(1+A₀)
        let Fc := 3*Csrc*(r*Real.exp (Cd*(1+A₀)*2^16))
        let Vcap := 3*Csrc*(r^3*Real.exp (Cd*(1+A₀)*4^16))
        let traceCap := (2:ℝ)^d₀*(Fc*weight d₀ A₁ r)
        let Dbase := max 1 Ce*Real.sqrt T*((2:ℝ)^d₀*Fc+Bc*traceCap)
        let Dmix := max 1 Cs*Vcap
        let growthLoss := 9+(dHigh:ℝ)*(Real.log Plo*((d₀:ℝ)+1)^2+((d₀:ℝ)+1)^5)
        let timeFactor := (1+12*(6*(1+3*|aWt|)*H)*(q:ℝ))^q
        let Dh := ((Dbase+Dmix)*timeFactor)*(r^d₀*Real.exp (Cd*(1+A₁+growthLoss)*(1+(d₀:ℝ))^16))
        let budget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc Csrc aWt bLin dHigh q
        let Aout := budget.2
        let Dcyl := budget.1
        ContDiffOn ℝ ∞ normal S → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
        (∀ i ∈ lev, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ prev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ j < q, 0 ≤ Bphase j) → (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        (∀ j < q, ∀ (t : I) l x,
          ‖orderedWordJet dAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x l‖ ≤
            Bphase j*weight (l+j) A r) →
        (∀ i ∈ prev, ∀ j < q, ∀ (t : I) l,
          let Jm := J 1 (M i ∘ Prod.fst) j l t
          let cap := Hm i j*weight (l+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ lev, ∀ j < q, ∀ (t : I) l,
          let Ju := J (amp t)⁻¹ (Upr i) j l t
          let cap := Hu i j*weight (l+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ l x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x l‖ ≤ H*weight (l+j) A r) →
        0 ≤ Dcyl ∧ A ≤ Aout ∧ ∃ G Mn : SpaceTime → SoundState,
          let Mnext := Function.update M n Mn
          let Vnext := fun i (z : SpaceTime × ℝ) => Mnext i z.1+Upr i z
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ i, i ≠ n → Mnext i = M i) ∧
          Function.update Vnext n (Upr n) = V₀ ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          (∀ z ∈ Si, soundJetResidual (old z) (fderiv ℝ (Mnext n) z)+
            soundSpaceOperator (Mnext n z) (fderiv ℝ old z) =
              -averageOf p (fun β => F₀ (z,β))) ∧
          (∀ (_ : ∀ t ∈ I, ∀ x, c t (-x) = c t x),
            (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) →
            (∀ i ∈ lev, ∀ w ∈ Ω, V₀ i (soundProfileInputReflect w) = soundStateReflect (V₀ i w)) →
            (∀ (t : I) x, G (t,-x) = soundStateReflect (G (t,x))) ∧
            ∀ (t : I) x, Mn (t,-x) = soundStateReflect (Mn (t,x))) ∧
          ∀ (t : I) j, j ≤ q → ∀ l,
            let Jm := J 1 (Mn ∘ Prod.fst) j l t
            let cap := Dcyl*weight (l+j) Aout r
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap ∧
            ∀ x, ‖Jm x‖ ≤ cap := by
  obtain ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,hRealize⟩ := exists_actualProfileMeanStage_of_exactClosedBackground_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr amp Bphase Hm Hu
    p Ω dAxis lev prev old V₀ F₀ J Csrc Z d₀ A₀ A₁ Fc Vcap traceCap Dbase Dmix growthLoss
    timeFactor Dh budget Aout Dcyl hNormal hAmp hOsc hPrev hBphase hProfPos hBJet hMeanJet hOscJet hBgHigh hZ
  have hlt {j : ℕ} (hj : j ≤ q-1) : j < q := by omega
  obtain ⟨hCsrc,hFamily,hSource⟩ := actualMeanForcing_uniformStageWords_of_normalizedOscillations
    hT hn hA (zero_le_one.trans hr) hPeak normal M Upr amp Bphase Hm Hu (q-1)
    hNormal hAmp hOsc hPrev (fun j hj => hBphase j (hlt hj)) hProfPos
    (fun j hj => hBJet j (hlt hj)) (fun i hi j hj => hMeanJet i hi j (hlt hj))
    (fun i hi j hj => hOscJet i hi j (hlt hj))
  obtain ⟨hDh,hAout,G,Mn,hG,hGread,hMn,hZeroMn,hEq,hReflect,hPhysical⟩ :=
    hRealize hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hCsrc hH hBc (by omega) hq normal V₀ hNormal hFamily hBgHigh hZ
      (fun j hj => hSource j (by omega))
  let Mnext := Function.update M n Mn
  let Vnext := fun i (z : SpaceTime × ℝ) => Mnext i z.1+Upr i z
  have hOther (i : ℕ) (hi : i ≠ n) : Mnext i = M i := Function.update_of_ne hi _ _
  have hVsame : Function.update Vnext n (Upr n) = V₀ := by
    funext i
    by_cases hi : i=n
    · subst i
      simp only [V₀,Function.update_self]
    · rw [Function.update_of_ne hi,show V₀ i = _ from Function.update_of_ne hi _ _]
      change (fun z : SpaceTime × ℝ => Mnext i z.1+Upr i z) = fun z => M i z.1+Upr i z
      rw [hOther i hi]
  have hGread' : EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si := by
    intro z hz
    rw [hGread hz]
    apply congrArg (fun F : ℝ → SoundState => -averageOf p F)
    funext β
    have hvn : V₀ n = Upr n := Function.update_self _ _ _
    dsimp only [F₀]
    rw [hvn]
  have hOldWeight : A ≤ Aout := by
    change A ≤ A₁+(1+A₁+growthLoss)
    have hlog : 0 ≤ Real.log Plo := Real.log_nonneg (one_le_two.trans hP)
    have hGrowth : 0 ≤ growthLoss := by dsimp only [growthLoss]; positivity
    have hA₀ : 0 ≤ A₀ := hA.trans (le_max_left A 33)
    have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
    exact (le_max_left A 33).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 1+A₀)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1+A₁+growthLoss)))
  have hDcyl : 0 ≤ Dcyl := mul_nonneg (by positivity : 0 ≤ 1+Real.sqrt p) hDh
  refine ⟨hDcyl,hOldWeight,G,Mn,hG,hGread',hMn,hZeroMn,hOther,hVsame,hEq,?_,?_,?_⟩
  · rintro ⟨t,x⟩ hz
    rw [Function.update_self,hEq ⟨t,Ioo_subset_Icc_self hz.1⟩ x]
    exact hGread' hz
  · intro hEven hNormalEven hVReflect
    have hPeriodic (i : ℕ) (hi : i ∈ lev) (z : SpaceTime) (hz : z ∈ S) :
        Function.Periodic (fun β => V₀ i (z,β)) p := by
      by_cases he : i=n
      · subst i
        rw [show V₀ n = Upr n from Function.update_self _ _ _]
        exact (hOsc n hi).2 z hz
      · rw [show V₀ i = (fun z => M i z.1+Upr i z) from Function.update_of_ne he _ _]
        exact fun β => congrArg (M i z + ·) ((hOsc i hi).2 z hz β)
    have hSourceRef := Seed.seedProfileMeanSource_reflect_on_closedSlab hT hn hNormal hG hNormalEven
      (fun i hi => ⟨hFamily i hi,hPeriodic i hi,hVReflect i hi⟩) hGread
    have hSource (t : I) (x : Space) : G (t,-x) = soundStateReflect (G (t,x)) := by
      have h := hSourceRef (show ((t:ℝ),-x) ∈ S from ⟨t.property,mem_univ _⟩)
      change soundStateReflect (G (t,-(-x))) = G (t,-x) at h
      simpa only [neg_neg] using h.symm
    exact ⟨hSource,hReflect hEven hSource⟩
  · have hBounds := profileMean_cylinderMixedWords_of_physical (a := aWt) (R := R) hT (zero_le_one.trans hr) hDh Mn q hMn
      (fun t j hj l => ⟨(hPhysical t j hj l).1,(hPhysical t j hj l).2.1,fun x => ((hPhysical t j hj l).2.2 x).2⟩)
    intro t j hj l
    obtain ⟨h₂,hb₂,h₀,hb₀,hPoint⟩ := hBounds.2 t j hj l
    have hW : 0 ≤ weight (l+j) Aout r := by unfold weight; positivity
    have hcap₀ : Dh ≤ Dcyl := by
      change Dh ≤ (1+Real.sqrt p)*Dh
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg p) hDh)
    have hcap₂ : Real.sqrt p*Dh ≤ Dcyl := by
      change Real.sqrt p*Dh ≤ (1+Real.sqrt p)*Dh
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_left hDh
    have h₂' : Real.sqrt p*(Dh*weight (l+j) Aout r) ≤ Dcyl*weight (l+j) Aout r := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcap₂ hW
    have h₀' := mul_le_mul_of_nonneg_right hcap₀ hW
    exact ⟨h₂,hb₂.trans h₂',h₀,hb₀.trans h₀',fun x => (hPoint x).trans h₀'⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 56000000 in
theorem exists_actualProfileMeanStep_of_precedingProfiles
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C Cs Cd Ce : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < Ce ∧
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
          (M : ℕ → SpaceTime → SoundState) (Upr : ℕ → SoundProfile) (amp : I → ℝ)
          (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
        let p := 2*Real.pi
        let Ω := S ×ˢ (univ : Set ℝ)
        let dAxis := transverseLabelAngleAxis
        let lev := Finset.Icc 1 n
        let prev := Finset.Icc 1 (n-1)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let V₀ := Function.update (fun i (z : SpaceTime × ℝ) => M i z.1+Upr i z) n (Upr n)
        let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (normal z.1) V₀ z+
          (inner ℝ (normal z.1) (Upr n z).fst • (profileAngleDerivative (V₀ 1) z).fst,0)
        let J (s : ℝ) (V : SoundProfile) (j l : ℕ) (t : I) :=
          profileSlabTimeWordJet dAxis s (profileSoundFibre V) j t l
        let Csrc := closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        let d₀ := bLin+2
        let A₀ := max A 33
        let A₁ := A₀+(1+A₀)
        let Fc := 3*Csrc*(r*Real.exp (Cd*(1+A₀)*2^16))
        let Vcap := 3*Csrc*(r^3*Real.exp (Cd*(1+A₀)*4^16))
        let traceCap := (2:ℝ)^d₀*(Fc*weight d₀ A₁ r)
        let Dbase := max 1 Ce*Real.sqrt T*((2:ℝ)^d₀*Fc+Bc*traceCap)
        let Dmix := max 1 Cs*Vcap
        let growthLoss := 9+(dHigh:ℝ)*(Real.log Plo*((d₀:ℝ)+1)^2+((d₀:ℝ)+1)^5)
        let timeFactor := (1+12*(6*(1+3*|aWt|)*H)*(q:ℝ))^q
        let _Dh := ((Dbase+Dmix)*timeFactor)*(r^d₀*Real.exp (Cd*(1+A₁+growthLoss)*(1+(d₀:ℝ))^16))
        let budget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc Csrc aWt bLin dHigh q
        let Aout := budget.2
        let Dcyl := budget.1
        ContDiffOn ℝ ∞ normal S → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
        (∀ i ∈ lev, ContDiffOn ℝ ∞ (Upr i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => Upr i (z,β)) p) →
        (∀ i ∈ prev, ContDiffOn ℝ ∞ (M i) S) →
        (∀ j < q, 0 ≤ Bphase j) → (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
        (∀ j < q, ∀ (t : I) l x,
          ‖orderedWordJet dAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x l‖ ≤
            Bphase j*weight (l+j) A r) →
        (∀ i ∈ prev, ∀ j < q, ∀ (t : I) l,
          let Jm := J 1 (M i ∘ Prod.fst) j l t
          let cap := Hm i j*weight (l+j) A r
          MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ i ∈ lev, ∀ j < q, ∀ (t : I) l,
          let Ju := J (amp t)⁻¹ (Upr i) j l t
          let cap := Hu i j*weight (l+j) A r
          MemLp Ju 2 (profileCylinderMeasure aWt R) ∧ lpNorm Ju 2 (profileCylinderMeasure aWt R) ≤ cap ∧
          MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ cap) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ l x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x l‖ ≤ H*weight (l+j) A r) →
        0 ≤ Dcyl ∧ A ≤ Aout ∧ ∃ G Mn : SpaceTime → SoundState,
          let Mnext := Function.update M n Mn
          let Vnext := fun i (z : SpaceTime × ℝ) => Mnext i z.1+Upr i z
          ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun β => F₀ (z,β))) Si ∧
          ContDiffOn ℝ ∞ Mn S ∧ (∀ x, (Mn (0,x)).snd = 0) ∧
          (∀ i, i ≠ n → Mnext i = M i) ∧
          Function.update Vnext n (Upr n) = V₀ ∧
          (∀ (t : I) x, soundJetResidual (old (t,x)) (fderiv ℝ Mn (t,x))+
            soundSpaceOperator (Mn (t,x)) (fderiv ℝ old (t,x)) = G (t,x)) ∧
          (∀ z ∈ Si, soundJetResidual (old z) (fderiv ℝ (Mnext n) z)+
            soundSpaceOperator (Mnext n z) (fderiv ℝ old z) =
              -averageOf p (fun β => F₀ (z,β))) ∧
          ∀ (t : I) j, j ≤ q → ∀ l,
            let Jm := J 1 (Mn ∘ Prod.fst) j l t
            let cap := Dcyl*weight (l+j) Aout r
            MemLp Jm 2 (profileCylinderMeasure aWt R) ∧ lpNorm Jm 2 (profileCylinderMeasure aWt R) ≤ cap ∧
            MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ cap ∧
            ∀ x, ‖Jm x‖ ≤ cap := by
  obtain ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,hBuild⟩ := exists_actualProfileMeanStep_of_precedingProfiles_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r H Bc Peak hA hr hH hBc hPeak n q hn hq normal M Upr amp Bphase Hm Hu
    p Ω dAxis lev prev old V₀ F₀ J Csrc Z d₀ A₀ A₁ Fc Vcap traceCap Dbase Dmix growthLoss
    timeFactor Dh budget Aout Dcyl hNormal hAmp hOsc hPrev hBphase hProfPos hBJet hMeanJet hOscJet hBgHigh hZ
  obtain ⟨hDcyl,hAout,G,Mn,hG,hGRead,hMn,hMn₀,hOther,hVsame,hPDE,hEq,_,hNorm⟩ :=
    hBuild hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hH hBc hPeak hn hq normal M Upr amp Bphase Hm Hu
      hNormal hAmp hOsc hPrev hBphase hProfPos hBJet hMeanJet hOscJet hBgHigh hZ
  exact ⟨hDcyl,hAout,G,Mn,hG,hGRead,hMn,hMn₀,hOther,hVsame,hPDE,hEq,hNorm⟩

end ChaplyginBlowup.Acoustic
