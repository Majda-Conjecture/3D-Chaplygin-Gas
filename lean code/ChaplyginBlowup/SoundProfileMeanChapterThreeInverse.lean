import ChaplyginBlowup.ExactClosedBackgroundInverseResiduals
import ChaplyginBlowup.ExactClosedBackgroundMeanRadius
import ChaplyginBlowup.ManuscriptAllOrderInverseFromClosedTrace
import ChaplyginBlowup.SoundProfileMeanSourceSobolevTrace
import ChaplyginBlowup.SoundProfileMeanLocalInverseReadout
import ChaplyginBlowup.PhysicalSoundCorrectionConstraints
import ChaplyginBlowup.WeightedInverseDensityReflection
import ChaplyginBlowup.SoundProfileReflection

/-! Apply the all-order Chapter 3 inverse to the original closed mean
forcing on one exact old background and one fixed spatial radius. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz
open Sobolev (angularFourierFactor)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_weightedMeanInverse_of_exactClosedBackground_with_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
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
        ∀ {p A r Csrc : ℝ}, 0 < p → 0 ≤ A → 1 ≤ r → 0 ≤ Csrc →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (normal : SpaceTime → Space) (V : ℕ → SoundProfile) (o : ℕ),
        let χ := conjugatingWeight aWt R
        let μ := densityMeasure (fun x => (χ x)^2)
        let θμ : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
        let force (z : SpaceTime) := -averageOf p (fun θ => profileKnownForce n (normal z) V (z,θ)+
          (inner ℝ (normal z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))
        let F := profileSoundFibre (meanProfileIntegrandWithin S n normal V)
        let Pjet (j l : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t l
        ContDiffOn ℝ ∞ normal S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
        (∀ j ≤ 2, ∀ (t : I) l, MemLp (Pjet j l t) 2 (μ.prod θμ) ∧
          lpNorm (Pjet j l t) 2 (μ.prod θμ) ≤ Csrc*weight (l+j+o) A r) →
        ∃ G : SpaceTime → SoundState, ContDiffOn ℝ ∞ G S ∧ EqOn G force Si ∧
          let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
          let Gcl (z : SpaceTime) := G (projIcc 0 T hT.le z.1,z.2)
          ∃ (F F₁ Z : List Space → Trace T EnergySpace) (W : SlabEnergy T),
            let src (w : List Space) := traceToLp hT.le (F w)
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t)) ∧
            (∀ w (t : I), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) I t) ∧
            (∀ t : I, (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) ∧
            IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*(Gcl z).snd) (fun z => (Gcl z).fst)
              (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            (∀ m, bLin ≤ m → angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
              Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                (angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                  manuscriptBackgroundSobolevNorm m Bg 0 0*
                    (angularFourierFactor*weightedInverseSourceSobolevNorm src bLin))) ∧
            ∃ M : SpaceTime → SoundState, ContDiffOn ℝ ∞ M S ∧ (∀ x, (M (0,x)).snd = 0) ∧
              (∀ (t : I) x, soundJetResidual (v' (t,x),c' (t,x)) (fderiv ℝ M (t,x))+
                soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v' z,c' z)) (t,x)) = G (t,x)) ∧
              (∀ (_ : ∀ t ∈ I, ∀ x, c t (-x) = c t x),
                (∀ (t : I) x, G (t,-x) = soundStateReflect (G (t,x))) →
                ∀ (t : I) x, M (t,-x) = soundStateReflect (M (t,x))) ∧
              let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
              let A := weightedProfileMeanCoefficient aWt R (fun z => energyPairMap (c' z,v' z))
              (∀ t : I, (Z [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) ∧
              ∀ j (t : I) x, profileSlabTimeSlice T u (j+1) t x = profileSlabTimeSlice T g j t x+
                ∑ k ∈ Finset.range (j+1), j.choose k • (profileSlabTimeSlice T (closedSoundSpatialOperator A) k t x)
                  (profileSlabTimeSlice T u (j-k) t x,fderiv ℝ (profileSlabTimeSlice T u (j-k) t) x) := by
  obtain ⟨ε,C,dHigh,hε,hC,hInvMain⟩ := exists_allOrderManuscriptWeightedInverse_of_closed_sobolev_trace_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin p A r Csrc hp hA hr hCsrc n hn normal V o χ μ θμ force F Pjet
    hNormal hProfiles hJets
  have hκpos := hκ₀.trans_le hκ
  have hPos : ∀ z ∈ S, 0 < c' z := fun z hz => hd.trans_le (hRange z.1 hz.1 z.2).1
  obtain ⟨hγ,_,_,hΓ,hΓRep,hEbg,hEbgRep⟩ := exactClosedBackground_inverse_residuals hT hU hc₂ hv₂ hSU hPos hExact
  obtain ⟨hΓcap,hγint⟩ := exactClosedBackground_massCaps_zero hT.le hγ
  obtain ⟨hR₁,hTR,hNeumann,hDrift⟩ := exactClosedBackground_meanInverseCaps_of_largeRadius hPwt hT.le hd
    (hd.le.trans hD) hC.le hInv.le hκpos hAbs hTP hdp hDp hCp hIp hκp hMP hR c' v' hγ hVel hJac
  have hLoOne : 1 ≤ Plo^a₀ := one_le_pow₀ (one_le_two.trans hP)
  have hLoZero : 0 ≤ Plo^a₀ := zero_le_one.trans hLoOne
  have hKdc : Kv+lpNorm (relativeMassResidual ρ v') ⊤ (slabVolume T)/2 ≤ Plo^a₀ := by
    change Kv+lpNorm (relativeMassResidual (fun z => (c' z)⁻¹) v') ⊤ (slabVolume T)/2 ≤ _
    simpa only [hΓcap,zero_div,add_zero] using hKv
  have hM : 2*Kv+lpNorm (relativeMassResidual ρ v') ⊤ (slabVolume T) ≤ Plo^a₀ := by
    change 2*Kv+lpNorm (relativeMassResidual (fun z => (c' z)⁻¹) v') ⊤ (slabVolume T) ≤ _
    simpa only [hΓcap,add_zero] using h2Kv
  have hEnvFull : ∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|relativeMassResidual ρ v' z| ≤ B ‖z.2‖ := by
    have hz : ∀ᵐ z ∂σ, z ∈ S := by
      change ∀ᵐ z ∂((timeMeasure T).prod (volume : Measure Space)), z ∈ S
      rw [← slabVolume_eq_prod]
      exact ae_slab_of_forall_interior fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    filter_upwards [hEnv,hz] with z h hz'
    have hzγ : relativeMassResidual ρ v' z = 0 := hγ hz'
    rw [hzγ,abs_zero,add_zero]
    exact h
  obtain ⟨G,hG,hGEq⟩ := exists_closedProfileMeanSource hT hp.le hn hNormal hProfiles
  obtain ⟨Fsrc,F₁,hF,hF₁,hFRep,hF₁Rep,hFT,hSrc,hSrcRep,hSrcMeas,_⟩ :=
    exists_closedMeanSource_SobolevTraces_of_integrand hT hp hAbs hR₁ hA hr hCsrc hn normal V G o
      hG hNormal hProfiles hGEq hJets
  let src (w : List Space) := traceToLp hT.le (Fsrc w)
  have hSrcEq : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (χ x*(G (t,x)).snd,χ x • (G (t,x)).fst) := by
    filter_upwards [hSrcRep] with t ht
    filter_upwards [ht] with x hx
    change _ = energyPairMap (χ x • ((G (t,x)).snd,(G (t,x)).fst))
    rw [map_smul]
    exact hx
  have hSrcMeas' : AEStronglyMeasurable (fun z => energyPairMap (χ z.2*(G z).snd,χ z.2 • (G z).fst)) σ := by
    have hEq : (fun z => energyPairMap (χ z.2*(G z).snd,χ z.2 • (G z).fst)) =
        fun z => χ z.2 • energyPairMap ((G z).snd,(G z).fst) := by
      funext z
      change energyPairMap (χ z.2 • ((G z).snd,(G z).fst)) = _
      rw [map_smul]
    rw [hEq]
    exact hSrcMeas
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,_,_,hCommute,hWeak,Yac,H,Z,_,_,_,_,hZ,hZRead,hZ₀,hHigh⟩ :=
    hInvMain hT hκ c v X Y O U hc hv hc₂ hv₂ Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hX hXm hY hYm hMap hFlow hZero hXY hXs hYs hK hk hCurv hOne
      B hBm hBA hB hTime hSpace hDensity hEnvFull hSmall
      (by change ManuscriptNewtonTrialLowGeometry.massIntegral T c' v' ≤ _; rw [hγint]; exact hLog)
      hP ha hAbs hR₁ hTR hTimeP hNeumann (by simpa only [inv_inv] using hDP) hdP hκP
      (by change Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c' v') ≤ _; rw [hγint,Real.exp_zero]; exact hLoOne)
      hKv hKdc hCP hdP hMPlo hDP hM h2Kv
      (by change lpNorm (relativeMassResidual (fun z => (c' z)⁻¹) v') ⊤ (slabVolume T) ≤ _;
          rw [hΓcap]; exact hLoZero) (by
        change T/Real.pi*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c' v'/2) ≤ _
        simpa only [hγint,zero_div,Real.exp_zero,mul_one] using hEll)
      Bg hBg hBgRep src (f := fun z => (G z).snd) (Fext := fun z => (G z).fst) hSrc hSrcEq hSrcMeas'
      (fun t ht x => by
        have h : relativeMassResidual ρ v' (t,x) = 0 := hγ ⟨Ioo_subset_Icc_self ht,mem_univ x⟩
        rw [h,norm_zero]; exact hB _)
      b₀ hB₀ hMoment 0 0 hΓ hΓRep hBLow Φ hΦ hΨ hRate hKflow hKflowP hFwd hInvF
      (by change κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c' v');
          simpa only [hγint,Real.exp_zero,mul_one] using hMargin)
      (hDrift.trans (by linarith only [hκpos])) hEbg hEbgRep
  let W := jointEnergyTrace hT.le (L Dsrc)
  let Gcl (z : SpaceTime) := G (projIcc 0 T hT.le z.1,z.2)
  have hGcl : G =ᵐ[σ] Gcl := by
    have ht : ∀ᵐ t ∂τ, t ∈ I := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      fun _ ht => Ioc_subset_Icc_self ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
    simp only [Gcl,projIcc_of_mem hT.le hz]
  have hWeakCl := hWeak.congr_slab
    (hGcl.mono fun z hz => congrArg (fun x : SoundState => (c' z)⁻¹^2*x.snd) hz)
    (hGcl.mono fun _ hz => congrArg Prod.fst hz) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  refine ⟨G,hG,hGEq,Fsrc,F₁,Z,W,hF,hF₁,hFT,fun t => hFRep [] t,hWeakCl,hZ,hZRead,hZ₀,?_,?_⟩
  · intro m hm
    obtain ⟨_,_,h⟩ := hHigh m hm
    exact h
  · have hRange' (z : SpaceTime) (hz : z ∈ slabInterior T) : d ≤ c' z ∧ c' z ≤ D ∧ ‖v' z‖ ≤ D := by
      obtain ⟨hLo,hHi,hV⟩ := hRange z.1 (Ioo_subset_Icc_self hz.1) z.2
      exact ⟨hLo,hHi,hV.trans ((mul_le_of_le_one_left (hd.le.trans hLo) hSub.le).trans hHi)⟩
    obtain ⟨M,hM,hM₀,hPDE,hRep,hRec⟩ := exists_closedProfileMean_of_localInverseOutput hT ha (zero_lt_one.trans_le hR₁) hU hSU
      c' v' G W hc₂ hv₂ hcm hvm Pc Pv hd hRange' hJac Z Fsrc F₁ hcS hvS hG hZ hF hF₁ hFT
      (fun t => hFRep [] t) hWeakCl hZRead hZ₀

    refine ⟨M,hM,hM₀,hPDE,?_,hRep,hRec⟩
    intro hEven hGReflect t x
    have hSf (u : ℝ) (hu : u ∈ I) (y : Space) : (G (u,-y)).snd = (G (u,y)).snd := by
      have h := congrArg Prod.snd (hGReflect ⟨u,hu⟩ y)
      simpa only [soundStateReflect_apply] using h
    have hVf (u : ℝ) (hu : u ∈ I) (y : Space) : (G (u,-y)).fst = -(G (u,y)).fst :=
      congrArg Prod.fst (hGReflect ⟨u,hu⟩ y)
    have hFixedD := soundSlabReflection_weightedDensitySource (a := aWt) (R := R)
      c' (fun z => (G z).snd) (fun z => (G z).fst) Dsrc hEven hSf hVf hDsrc
    have hFixedL := hCommute hEven Dsrc
    rw [hFixedD] at hFixedL
    have hFixedW : soundSlabReflection T W = W := by
      change soundSlabReflection T (jointEnergyTrace hT.le (L Dsrc)) = jointEnergyTrace hT.le (L Dsrc)
      rw [← jointEnergyTrace_soundTraceReflection,hFixedL]
    have hFixedZ := soundTraceReflection_of_weightedInverseReadout hT c' W (Z []) hEven hFixedW hZRead
    let u (s : I) (y : Space) := soundFibreEquiv (M (s,y))
    have hContinuity (s : I) : Continuous (u s) := by
      exact soundFibreEquiv.continuous.comp (continuousOn_univ.mp (hM.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨s.property,mem_univ y⟩)))
    have hPhys := physicalSoundRepresentative_reflection (a := aWt) (R := R) (Z []) hFixedZ.symm u hContinuity hRep t (-x)
    have hMap (z : SoundState) : soundFibreReflection (soundFibreEquiv z) = soundFibreEquiv (soundStateReflect z) := by
      rcases z with ⟨zv,zc⟩
      rfl
    apply soundFibreEquiv.injective
    simpa only [u,neg_neg,hMap] using hPhys

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_weightedMeanInverse_of_exactClosedBackground
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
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
        ∀ {p A r Csrc : ℝ}, 0 < p → 0 ≤ A → 1 ≤ r → 0 ≤ Csrc →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (normal : SpaceTime → Space) (V : ℕ → SoundProfile) (o : ℕ),
        let χ := conjugatingWeight aWt R
        let μ := densityMeasure (fun x => (χ x)^2)
        let θμ : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
        let force (z : SpaceTime) := -averageOf p (fun θ => profileKnownForce n (normal z) V (z,θ)+
          (inner ℝ (normal z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))
        let F := profileSoundFibre (meanProfileIntegrandWithin S n normal V)
        let Pjet (j l : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t l
        ContDiffOn ℝ ∞ normal S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
        (∀ j ≤ 2, ∀ (t : I) l, MemLp (Pjet j l t) 2 (μ.prod θμ) ∧
          lpNorm (Pjet j l t) 2 (μ.prod θμ) ≤ Csrc*weight (l+j+o) A r) →
        ∃ G : SpaceTime → SoundState, ContDiffOn ℝ ∞ G S ∧ EqOn G force Si ∧
          let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
          let Gcl (z : SpaceTime) := G (projIcc 0 T hT.le z.1,z.2)
          ∃ (F F₁ Z : List Space → Trace T EnergySpace) (W : SlabEnergy T),
            let src (w : List Space) := traceToLp hT.le (F w)
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t)) ∧
            (∀ w (t : I), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) I t) ∧
            (∀ t : I, (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) ∧
            IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*(Gcl z).snd) (fun z => (Gcl z).fst)
              (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            (∀ m, bLin ≤ m → angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
              Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                (angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                  manuscriptBackgroundSobolevNorm m Bg 0 0*
                    (angularFourierFactor*weightedInverseSourceSobolevNorm src bLin))) ∧
            ∃ M : SpaceTime → SoundState, ContDiffOn ℝ ∞ M S ∧ (∀ x, (M (0,x)).snd = 0) ∧
              (∀ (t : I) x, soundJetResidual (v' (t,x),c' (t,x)) (fderiv ℝ M (t,x))+
                soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v' z,c' z)) (t,x)) = G (t,x)) ∧
              let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
              let A := weightedProfileMeanCoefficient aWt R (fun z => energyPairMap (c' z,v' z))
              (∀ t : I, (Z [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) ∧
              ∀ j (t : I) x, profileSlabTimeSlice T u (j+1) t x = profileSlabTimeSlice T g j t x+
                ∑ k ∈ Finset.range (j+1), j.choose k • (profileSlabTimeSlice T (closedSoundSpatialOperator A) k t x)
                  (profileSlabTimeSlice T u (j-k) t x,fderiv ℝ (profileSlabTimeSlice T u (j-k) t) x) := by
  obtain ⟨ε,C,dHigh,hε,hC,hRun⟩ := exists_weightedMeanInverse_of_exactClosedBackground_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin p A r Csrc hp hA hr hCsrc n hn normal V o χ μ θμ force F Pjet
    hNormal hProfiles hJets
  obtain ⟨G,hG,hGEq,Fsrc,F₁,Z,W,hF,hF₁,hFT,hFRep,hWeak,hZ,hZRead,hZ₀,hHigh,M,hM,hM₀,hPDE,_,hRep,hRec⟩ :=
    hRun hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hp hA hr hCsrc hn normal V o hNormal hProfiles hJets
  exact ⟨G,hG,hGEq,Fsrc,F₁,Z,W,hF,hF₁,hFT,hFRep,hWeak,hZ,hZRead,hZ₀,hHigh,M,hM,hM₀,hPDE,hRep,hRec⟩

end ChaplyginBlowup.Acoustic
