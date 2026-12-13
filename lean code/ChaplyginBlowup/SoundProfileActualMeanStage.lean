import ChaplyginBlowup.SoundProfileMeanChapterThreeInverse
import ChaplyginBlowup.SoundProfileMeanUniformPhysicalBounds

/-! Solve the actual mean equation in the finite expansion by the original
right inverse on a fixed exact background, then bound the mixed jets
of the very same solution. The low source cost is read from its own
closed traces. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 28000000 in
theorem exists_actualProfileMeanStage_of_exactClosedBackground_with_reflection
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
        ∀ {A r Csrc H Bc : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ Csrc → 0 ≤ H → 0 ≤ Bc →
        ∀ {n q : ℕ}, 1 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space) (V : ℕ → SoundProfile),
        let p := 2*Real.pi
        let χ := conjugatingWeight aWt R
        let μ := densityMeasure (fun x => (χ x)^2)
        let θμ : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
        let force (z : SpaceTime) := -averageOf p (fun θ => profileKnownForce n (normal z) V (z,θ)+
          (inner ℝ (normal z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))
        let F := profileSoundFibre (meanProfileIntegrandWithin S n normal V)
        let Pjet (j l : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t l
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
        let Aout := A₁+(1+A₁+growthLoss)
        ContDiffOn ℝ ∞ normal S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ l x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x l‖ ≤ H*weight (l+j) A r) →
        (∀ j < q, ∀ (t : I) l, MemLp (Pjet j l t) 2 (μ.prod θμ) ∧
          lpNorm (Pjet j l t) 2 (μ.prod θμ) ≤ Csrc*weight (l+j+1) A r) →
        0 ≤ Dh ∧ 0 ≤ Aout ∧ ∃ G M : SpaceTime → SoundState,
          ContDiffOn ℝ ∞ G S ∧ EqOn G force Si ∧ ContDiffOn ℝ ∞ M S ∧
          (∀ x, (M (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (v' (t,x),c' (t,x)) (fderiv ℝ M (t,x))+
            soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v' z,c' z)) (t,x)) = G (t,x)) ∧
          (∀ (_ : ∀ t ∈ I, ∀ x, c t (-x) = c t x),
            (∀ (t : I) x, G (t,-x) = soundStateReflect (G (t,x))) →
            ∀ (t : I) x, M (t,-x) = soundStateReflect (M (t,x))) ∧
          ∀ (t : I) j, j ≤ q → ∀ l,
            let J (x : Space) := orderedWordJet axis (fun y => soundFibreEquiv (profileSlabTimeSlice T M j t y)) x l
            let cap := Dh*weight (l+j) Aout r
            MemLp J 2 μ ∧ lpNorm J 2 μ ≤ cap ∧ ∀ x, χ x*‖J x‖ ≤ cap ∧ ‖J x‖ ≤ cap := by
  obtain ⟨ε,C,dHigh,hε,hC,hSolve⟩ := exists_weightedMeanInverse_of_exactClosedBackground_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  obtain ⟨Cs,Cd,Ce,hCs,hCd,hCe,hMixed⟩ := exists_profileMean_uniformPhysicalMixedBounds_of_actualInverse
  obtain ⟨Cshift,hCshift,hShift⟩ := lemma_3_4
  refine ⟨ε,C,Cs,max Cd Cshift,Ce,dHigh,hε,hC,hCs,hCd.trans_le (le_max_left _ _),hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r Csrc H Bc hA hr hCsrc hH hBc n q hn hq normal V
    p χ μ θμ force F Pjet Z d₀ A₀ A₁ Fc Vcap traceCap Dbase Dmix growthLoss timeFactor Dh Aout
    hNormal hV hBgHigh hZ hSource
  have hp : 0 < p := by dsimp only [p]; positivity
  have hR₁ : 1 ≤ R := (one_le_pow₀ (one_le_two.trans hPwt)).trans hR
  obtain ⟨G,hG,hEq,Fsrc,F₁,W,_W,hF,_,_,hFRep,_,hW,_,_,hHigh,M,hM,hM₀,hMEq,hReflection,hWRep,hRec⟩ :=
    hSolve hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hp hA hr hCsrc hn normal V 1 hNormal hV
      (fun j hj => hSource j (by omega))
  have hA₀ : 0 ≤ A₀ := hA.trans (le_max_left _ _)
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hFc : 0 ≤ Fc := by dsimp only [Fc]; positivity
  let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
  have hg : ContDiffOn ℝ ∞ g S :=
    ((conjugatingWeight_contDiff aWt R).comp contDiff_snd).contDiffOn.smul
      (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  have hBaseSlice (t : I) : profileSlabTimeSlice T g 0 t = fun x => g (t,x) := by
    funext x
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hgBase (t : I) : ContDiff ℝ ∞ (fun x => g (t,x)) :=
    hBaseSlice t ▸ profileSlabTimeSlice_contDiff hT hg 0 t
  have hTrace : ‖spatialSobolevTraceSize Fsrc d₀‖ ≤ traceCap := by
    apply norm_spatialSobolevTraceSize_le_of_orderedJetBounds hA₁ hr hFc d₀ Fsrc
      (fun t x => g (t,x)) hgBase (hF d₀) hFRep
    intro t l _
    change MemLp (fun x => orderedWordJet axis (fun y => g (t,y)) x l) 2 volume ∧
      lpNorm (fun x => orderedWordJet axis (fun y => g (t,y)) x l) 2 volume ≤ _
    rw [← hBaseSlice t]
    have h₀ := closedMeanSource_conjugatedMixedL2_of_integrand hT hp hAbs hR₁ hA hr hCsrc hn
      (b := normal) (V := V) (G := G) 0 l 1 t hG hNormal hV hEq (fun i _ => hSource 0 (by omega) t i)
    have hl := (hShift l 1 A₀ 0 r 1 hA₀ le_rfl hr zero_lt_one le_rfl).1
    have hCost : weight (l+1) A₀ r ≤ (r*Real.exp (max Cd Cshift*(1+A₀)*2^16))*weight l A₁ r := by
      have hShift' : weight (l+1) A₀ r ≤ (r*Real.exp (Cshift*(1+A₀)*2^16))*weight l A₁ r := by
        simpa only [A₁,zero_mul,Real.exp_zero,one_mul,add_zero,inv_one,one_pow,mul_one,pow_one,Nat.cast_one,
          one_add_one_eq_two] using hl
      refine hShift'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (zero_le_one.trans hr)) (by unfold weight; positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    refine ⟨h₀.1,h₀.2.trans ?_⟩
    simpa only [Nat.add_zero,Fc,mul_assoc] using mul_le_mul_of_nonneg_left hCost (show 0 ≤ 3*Csrc by positivity)
  have hEst := hMixed hT hP hp ha hAbs hR₁ hA hr hCsrc hH hBc hn bLin q 1 a₀ dHigh
    v' c' normal V M G Bg W Fsrc hvS hcS hM hG hNormal hV hEq hW hF hWRep hFRep
    (hRec 0) hBLow hHigh hBgHigh hZ (fun t j hj => hSource j (by omega) t)
  let Fc₀ := 3*Csrc*(r*Real.exp (Cd*(1+A₀)*2^16))
  let Vcap₀ := 3*Csrc*(r^3*Real.exp (Cd*(1+A₀)*4^16))
  let Dold := ((max 1 Ce*Real.sqrt T*((2:ℝ)^d₀*Fc₀+Bc*‖spatialSobolevTraceSize Fsrc d₀‖)+max 1 Cs*Vcap₀)*
    timeFactor)*(r^d₀*Real.exp (Cd*(1+A₁+growthLoss)*(1+(d₀:ℝ))^16))
  have hFc₀ : Fc₀ ≤ Fc := by
    dsimp only [Fc₀,Fc]
    gcongr
    exact le_max_left _ _
  have hVc₀ : Vcap₀ ≤ Vcap := by
    dsimp only [Vcap₀,Vcap]
    gcongr
    exact le_max_left _ _
  have hLoss : 0 ≤ growthLoss := by
    have := Real.log_nonneg (one_le_two.trans hP)
    dsimp only [growthLoss]
    positivity
  have hCdUse : Cd ≤ max Cd Cshift := le_max_left _ _
  have hD : Dold ≤ Dh := by
    have : 0 ≤ Fc₀ := by dsimp only [Fc₀]; positivity
    have : 0 ≤ Vcap₀ := by dsimp only [Vcap₀]; positivity
    have : 0 ≤ Vcap := by dsimp only [Vcap]; positivity
    have : 0 ≤ traceCap := (norm_nonneg _).trans hTrace
    have : 0 ≤ timeFactor := by dsimp only [timeFactor]; positivity
    dsimp only [Dold,Dh,Dbase,Dmix]
    gcongr
  have hOld : 0 ≤ Dold := by
    simpa only [Dold,Fc₀,Vcap₀,d₀,A₀,A₁,growthLoss,timeFactor,Nat.cast_one,one_add_one_eq_two,pow_one,
      show (1:ℕ)+2=3 from rfl, show (1:ℝ)+((3:ℕ):ℝ)=4 by norm_num] using hEst.1
  refine ⟨hOld.trans hD,hEst.2.1,G,M,hG,hEq,hM,hM₀,hMEq,hReflection,?_⟩
  intro t j hj l
  have h := hEst.2.2 t j hj l
  have hCap : Dold*weight (l+j) Aout r ≤ Dh*weight (l+j) Aout r :=
    mul_le_mul_of_nonneg_right hD (by unfold weight; positivity)
  have hSame : let J (x : Space) :=
        orderedWordJet axis (fun y => soundFibreEquiv (profileSlabTimeSlice T M j t y)) x l
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ Dold*weight (l+j) Aout r ∧
        ∀ x, χ x*‖J x‖ ≤ Dold*weight (l+j) Aout r ∧ ‖J x‖ ≤ Dold*weight (l+j) Aout r := by
    simpa only [Dold,Fc₀,Vcap₀,d₀,A₀,A₁,Aout,growthLoss,timeFactor,Nat.cast_one,one_add_one_eq_two,pow_one,
      show (1:ℕ)+2=3 from rfl, show (1:ℝ)+((3:ℕ):ℝ)=4 by norm_num] using h
  exact ⟨hSame.1,hSame.2.1.trans hCap,fun x => ⟨(hSame.2.2 x).1.trans hCap,(hSame.2.2 x).2.trans hCap⟩⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 28000000 in
theorem exists_actualProfileMeanStage_of_exactClosedBackground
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
        ∀ {A r Csrc H Bc : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ Csrc → 0 ≤ H → 0 ≤ Bc →
        ∀ {n q : ℕ}, 1 ≤ n → 3 ≤ q → ∀ (normal : SpaceTime → Space) (V : ℕ → SoundProfile),
        let p := 2*Real.pi
        let χ := conjugatingWeight aWt R
        let μ := densityMeasure (fun x => (χ x)^2)
        let θμ : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
        let force (z : SpaceTime) := -averageOf p (fun θ => profileKnownForce n (normal z) V (z,θ)+
          (inner ℝ (normal z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))
        let F := profileSoundFibre (meanProfileIntegrandWithin S n normal V)
        let Pjet (j l : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t l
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
        let Aout := A₁+(1+A₁+growthLoss)
        ContDiffOn ℝ ∞ normal S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
        (∀ m, d₀ ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j < q → ∀ l x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x l‖ ≤ H*weight (l+j) A r) →
        (∀ j < q, ∀ (t : I) l, MemLp (Pjet j l t) 2 (μ.prod θμ) ∧
          lpNorm (Pjet j l t) 2 (μ.prod θμ) ≤ Csrc*weight (l+j+1) A r) →
        0 ≤ Dh ∧ 0 ≤ Aout ∧ ∃ G M : SpaceTime → SoundState,
          ContDiffOn ℝ ∞ G S ∧ EqOn G force Si ∧ ContDiffOn ℝ ∞ M S ∧
          (∀ x, (M (0,x)).snd = 0) ∧
          (∀ (t : I) x, soundJetResidual (v' (t,x),c' (t,x)) (fderiv ℝ M (t,x))+
            soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v' z,c' z)) (t,x)) = G (t,x)) ∧
          ∀ (t : I) j, j ≤ q → ∀ l,
            let J (x : Space) := orderedWordJet axis (fun y => soundFibreEquiv (profileSlabTimeSlice T M j t y)) x l
            let cap := Dh*weight (l+j) Aout r
            MemLp J 2 μ ∧ lpNorm J 2 μ ≤ cap ∧ ∀ x, χ x*‖J x‖ ≤ cap ∧ ‖J x‖ ≤ cap := by
  obtain ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,hBuild⟩ := exists_actualProfileMeanStage_of_exactClosedBackground_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,Cs,Cd,Ce,dHigh,hε,hC,hCs,hCd,hCe,?_⟩
  intro T κeff hT hκ c v X Y O U c' v' ρ τ σ I S Si hc hv hc₂ hv₂ hExact Pc Pv hcm hvm
    cExt hcExt hcLo CExt VExt KcExt KvExt hCext hVext hKcExt hKvExt hRange hOdd hO hU hSO hSU hcS hvS
    hX hXm hY hYm hMap hFlow hZero hXY hXs hYs Kcurv k hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv r₀
    hSmall hLog Plo Pwt aWt R hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac Kv
    hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
    Kflow hKflow hKflowP hFwd hInvF hMargin A r Csrc H Bc hA hr hCsrc hH hBc n q hn hq normal V
    p χ μ θμ force F Pjet Z d₀ A₀ A₁ Fc Vcap traceCap Dbase Dmix growthLoss timeFactor Dh Aout
    hNormal hV hBgHigh hZ hSource
  obtain ⟨hDh,hAout,G,M,hG,hEq,hM,hM₀,hPDE,_,hWords⟩ :=
    hBuild hT hκ c v X Y O U hc hv hc₂ hv₂ hExact Pc Pv hcm hvm hcExt hcLo hCext hVext hKcExt hKvExt
      hRange hOdd hO hU hSO hSU hcS hvS hX hXm hY hYm hMap hFlow hZero hXY hXs hYs
      hK hk hCurv hOne B hBm hBA hB hTime hSpace hDensity hEnv hSmall hLog
      hP hPwt ha hAbs hR hTP hdp hDp hCp hIp hκp hMP hVel hJac
      hTimeP hDP hdP hκP hKv hCP hMPlo h2Kv hEll Bg hBg hBgRep b₀ hB₀ hMoment hBLow Φ hΦ hΨ hRate
      hKflow hKflowP hFwd hInvF hMargin hA hr hCsrc hH hBc hn hq normal V hNormal hV hBgHigh hZ hSource
  exact ⟨hDh,hAout,G,M,hG,hEq,hM,hM₀,hPDE,hWords⟩

end ChaplyginBlowup.Acoustic
