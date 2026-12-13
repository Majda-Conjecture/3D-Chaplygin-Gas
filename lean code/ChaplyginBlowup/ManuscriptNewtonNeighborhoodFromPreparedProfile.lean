import ChaplyginBlowup.ManuscriptNewtonTrialGeometryFromPreparedProfile
import ChaplyginBlowup.ManuscriptNewtonTrialFlowFromWeightedCaps
import ChaplyginBlowup.ScaledSoundTrialCommonPhysicalCaps
import ChaplyginBlowup.ScaledSoundTrialResidualReadouts
import ChaplyginBlowup.ManuscriptNewtonResidualBudgetAssembly
import ChaplyginBlowup.ClosedSpatialTraceJetIdentity

/-! A single prepared profile and uniform scalar reserves give the
low geometry of every actual trial on the same graph ball. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

set_option maxRecDepth 6500 in
set_option maxHeartbeats 45000000 in
theorem manuscriptNewtonTrialNeighborhood_of_prepared_profile
    {T freq d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ P K e m κ Q₀ η Kflow Bflow : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hd : 0 < d) (hD : 0 ≤ D) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hInv : 1 ≤ Cinv) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ)
    (ha : 1 < a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hTR : T ≤ R)
    (hP : 2 ≤ P) (hG : 1 ≤ G) (hLog : Real.log P ≤ Bphys*G)
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hm₂ : m ≤ 1/2) (hQ₀ : 0 ≤ Q₀)
    (hη : 0 ≤ η) (hηε : η ≤ ε) (hQmax : ε^(4/3:ℝ) ≤ Qmax)
    (hKflow : 1 ≤ Kflow) (hBflow : 0 ≤ Bflow)
    (bLin b dGraph de : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b)
    (c₀ : SpaceTime → ℝ) (v₀ : SpaceTime → Space)
    (hc₀ : ContDiff ℝ 2 c₀) (hv₀ : ContDiff ℝ 2 v₀)
    (Pv₀ : ClosedBackgroundSobolevPath hT v₀ 0)
    (Γ₀ : List Space → Trace T (HilbertSpatialL2 ℝ)) (Φ₀ : ℝ → Space ≃ₜ Space) (B : ℝ → ℝ) :
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X₀ (z : SpaceTime) := Φ₀ z.1 z.2
    let ρ₀ (z : SpaceTime) := (c₀ z)⁻¹
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let Cjet := exists_scaledSoundTrial_commonPhysicalCaps.choose
    let δ := Cjet*(freq^6*Real.exp (-γ*G))
    let H := 3+(1+D+K)/d+K*(1+D)/d^2
    let A := K+(H+1)*δ
    let Δ := (H*(K+1)+4*K+D+2)*δ
    let d₀ := dGraph+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let F (q : ℕ) := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/angularFourierFactor
    let Cres := (exists_scaledSoundTrialResidualPair_of_lifts bLin b dGraph (by omega) hb).choose
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
    (∀ q, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+q),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b q) u = base) →
    (∀ (t : I), (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v₀ c₀ (t,x)) →
    (∀ (t : I), ContDiff ℝ ∞ (fun x => soundPerturbation v₀ c₀ (t,x))) →
    ‖base‖+Real.exp (-γ*G) ≤ P^dGraph →
    freq ≤ P → max (F (bLin+4)) (F (bLin+2)) ≤ P → P⁻¹ ≤ d → D ≤ P →
    A*(1+D)+3*D*A ≤ P^de → Real.log (2+angularFourierFactor*(1+Cres)) ≤ Bphys →
    ((max d₀ (max k₀ de)+1:ℕ):ℝ) ≤ dLow →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      d+e ≤ c₀ z ∧ c₀ z ≤ D-e ∧ ‖v₀ z‖+(1+ν)*e ≤ ν*c₀ z ∧
        ‖fderiv ℝ c₀ z‖ ≤ K ∧ ‖fderiv ℝ v₀ z‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v₀) z‖ ≤ K ∧ |relativeMassResidual ρ₀ v₀ z| ≤ K) →
    δ ≤ 1 → δ ≤ e →
    ManuscriptNewtonTrialLowGeometry.massIntegral T c₀ v₀+T*(H*δ) ≤ m →
    (Q₀+Δ)*T^2/Real.pi^2 ≤ (1-κ)*(1-m) →
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ₀ v₀ z q,q⟫ ≤ Q₀*‖q‖^2) →
    Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ B ‖x‖) →
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ ≤ ENNReal.ofReal (ε-η) →
    ((2+H)*δ)*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ))) ≤ η/2 →
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ₀ l t)) →
    (∀ t : I, (Γ₀ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual ρ₀ v₀ (t,x)) →
    ClosedSlabFlowRegularity T X₀ v₀ → (∀ x, X₀ (0,x) = x) →
    (∀ t : I, ContDiff ℝ ∞ (Φ₀ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ₀ t).symm : Space → Space)) →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ₀ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ₀ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X₀ (z.1,x)) z.2) S) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X₀ (t,x)-x)) →
    (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => X₀ (t,y)) x‖ ≤ Bflow) →
    T*(Kflow^2*(Bflow+1)*δ) ≤ 1 → Kflow*Real.exp 1 ≤ P^dLow →
    1+D+d⁻¹+(1-ν)⁻¹ ≤ P^dLow → 1+T+T⁻¹ ≤ P^dLow →
    (∀ (s : SpaceTime → ℝ) (w : SpaceTime → Space), ContDiff ℝ 2 w →
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        let χ := conjugatingWeight a R x
        χ*‖w z‖ ≤ δ ∧ χ*‖fderiv ℝ w z‖ ≤ δ) →
      let c := c₀+s
      let v := v₀+w
      (∀ (t : I) x, |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)-
        relativeMassResidual ρ₀ v₀ (t,x)| ≤ H*δ) →
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ 2 →
      let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
      let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
        Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm
          (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4) →
    ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro p I S X₀ ρ₀ μ Cjet δ H A Δ d₀ k₀ F Cres Z base hBaseLift hBaseRep hBaseSmooth
    hNorm hFreq hFP hdP hDP heP hCres hOrder hBase hδ₁ hδe hMass hQ hSign
    hB hBmono hB₀ hRad hBR hRadSmall hΓ₀ hΓ₀Rep hFlow hStart hX hY hXF hYF hXJets hDisp hX₂
    hSmallFlow hFlowP hSound hTime hRadius
  unfold ManuscriptNewtonTrialNeighborhood
  intro E Erest W J z hz _ hLift c v Bg hc hv hcS hvS hRep hBg hBgRep
  let s := c-c₀
  let w := v-v₀
  have hs : ContDiff ℝ 2 s := hc.sub hc₀
  have hw : ContDiff ℝ 2 w := hv.sub hv₀
  have hcEq : c₀+s = c := by funext y; change c₀ y+(c y-c₀ y) = c y; ring
  have hvEq : v₀+w = v := by funext y; change v₀ y+(v y-v₀ y) = v y; abel
  have hU (t : I) : ContDiff ℝ ∞ (fun x => soundPerturbation (v₀+w) (c₀+s) (t,x)) := by
    rw [hcEq,hvEq]
    exact energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hURep (t : I) : (Z (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation (v₀+w) (c₀+s) (t,x) := by
    rw [hcEq,hvEq]
    exact hRep t
  obtain ⟨hCjet,hJets⟩ := exists_scaledSoundTrial_commonPhysicalCaps.choose_spec
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hA : 0 ≤ A := by dsimp only [A,H]; positivity
  have hδz : Cjet*(freq^6*‖z‖) ≤ δ :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) hCjet.le
  let bounds := @hJets T freq a R hT hf ha₀ ha' hR b (by omega) base z hLift c₀ s v₀ w
    hc₀ hs hv₀ hw hBaseSmooth hU hBaseRep hURep
  have hCorr (t : I) (x : Space) : let y : SpaceTime := (t,x)
      let χ := conjugatingWeight a R x
      χ*|s y| ≤ δ ∧ χ*‖w y‖ ≤ δ ∧ χ*‖fderiv ℝ s y‖ ≤ δ ∧
        χ*‖fderiv ℝ w y‖ ≤ δ ∧ χ*‖fderiv ℝ (velocityJacobian w) y‖ ≤ δ := by
    obtain ⟨hS,hW,hDs,hDw,hDJ⟩ := bounds t x
    exact ⟨hS.trans hδz,hW.trans hδz,hDs.trans hδz,hDw.trans hδz,hDJ.trans hδz⟩
  have hState (t : I) (x : Space) : let y : SpaceTime := (t,x)
      d ≤ c y ∧ c y ≤ D ∧ ‖v y‖ ≤ D ∧ ‖fderiv ℝ c y‖ ≤ A ∧ ‖fderiv ℝ v y‖ ≤ A ∧
        ‖velocityJacobian v y‖ ≤ A ∧ |relativeMassResidual (fun q => (c q)⁻¹) v y| ≤ A := by
    obtain ⟨hLo,hHi,hSub,hDc,hDv,hDJ,hΓ⟩ := hBase t x
    obtain ⟨hS,hW,hDs,hDw,hJ⟩ := hCorr t x
    obtain ⟨hRange,hV',hDc',hDv',hJ',_,hΓ',_⟩ := @manuscriptNewtonTrial_closedState_of_weighted_caps
      c₀ s v₀ w (t,x) a R d D ν K δ e ha₀ hd hD hν hν₁ hK hδ hδ₁ hδe hc₀ hs hv₀ hw
      hLo hHi hSub hDc hDv hDJ hΓ hS hW hDs hDw hJ
    rw [← hcEq,← hvEq]
    exact ⟨hRange.1,hRange.2.1,hV',hDc',hDv',hJ',hΓ'⟩
  have hRange (t : I) (x : Space) : c (t,x) ∈ Icc P⁻¹ P :=
    ⟨hdP.trans (hState t x).1,(hState t x).2.1.trans hDP⟩
  have hn : ‖base+z‖ ≤ P^dGraph :=
    (norm_add_le _ _).trans ((add_le_add le_rfl hz).trans hNorm)
  let data := exists_scaledSoundTrialResidualPair_of_lifts bLin b dGraph (by omega) hb
  obtain ⟨hCres₀,hRead⟩ := data.choose_spec
  obtain ⟨V,Γ,Ebg,hV,hVRep,hΓ,hEbg,hΓRep,hEbgRep,hVBound,hRE,_,⟨Pv⟩⟩ :=
    @hRead T freq a R P hT hf ha₀ ha' hR hP hFreq hFP base z hBaseLift hLift hn
      c v (hc.of_le (by norm_num)) (hv.of_le (by norm_num)) hcS hvS hRange hRep
  have hSame : V 0 = Bg := closedSpatialTraceJets_eq_of_interiorRepresentative hT (V 0) Bg
    (soundPerturbation v c) (hV 0) hBg (fun t _ => hVRep t) (fun t _ => hBgRep t)
  have hBgBound : ‖spatialSobolevTraceSize Bg (bLin+6)‖ ≤ P^d₀ :=
    hSame ▸ hVBound
  have hEss := (@manuscriptNewtonTrial_slabCaps_of_closedState T d D A
    hd hD hA c v (hc.of_le (by norm_num)) (hv.of_le (by norm_num)) hState).2.2.2.2.2
  obtain ⟨P',hPP',hLog',hBudget⟩ := @exists_manuscriptNewtonResidualBudget_parameter T P G Bphys Cres
    hP hG hLog hCres₀.le bLin d₀ k₀ de c v Bg Γ Ebg hBgBound hRE
    (hEss.trans (ENNReal.ofReal_le_ofReal heP))
  rw [max_eq_left hCres] at hLog'
  have hP' : 2 ≤ P' := hP.trans hPP'
  have hdLow : 0 ≤ dLow := (Nat.cast_nonneg (α := ℝ) _).trans hOrder
  have hPPow : P^dLow ≤ P'^dLow := Real.rpow_le_rpow (zero_le_two.trans hP) hPP' hdLow
  have hBudget' : ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
      angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
      eLpNorm (momentumResidual (fun q => (c q)⁻¹) v) ⊤ (slabVolume T) ≤ ENNReal.ofReal (P'^dLow) := by
    refine hBudget.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hP') hOrder
  obtain ⟨Φ,hInit,hODE,_,_,hΦ⟩ := @exists_initializedNewtonTrialParticleFlow_of_weighted_caps
    T Kflow Bflow δ a R hT (zero_le_one.trans hKflow) hBflow hδ ha₀ hSmallFlow
    Φ₀ v₀ v Pv₀ Pv hv₀ hv hFlow hStart hX hY hXF hYF hXJets hDisp hX₂
    (fun t x => ⟨(hCorr t x).2.1,(hCorr t x).2.2.2.1⟩)
  have hFlow₁ : 1 ≤ Kflow*Real.exp 1 := one_le_mul_of_one_le_of_one_le hKflow (Real.one_le_exp zero_le_one)
  have hAffΓ (t : I) : (Γ [] t : Space → ℝ) =ᵐ[volume]
      fun x => relativeMassResidual (fun q => ((c₀+s) q)⁻¹) (v₀+w) (t,x) := by
    rw [hcEq,hvEq]
    exact hΓRep t
  have hAffE (t : I) : (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
      fun x => spatialOperatorEntries (velocityJacobian
        (momentumResidual (fun q => ((c₀+s) q)⁻¹) (v₀+w)) (t,x)) := by
    rw [hcEq,hvEq]
    exact hEbgRep t
  have h := @exists_manuscriptNewtonTrialLowGeometry_of_prepared_profile
    T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R P' K δ e m κ Q₀ η
    hT hd hD hν hν₁ hInv hκ₀ hκ ha (zero_lt_one.trans_le hR) hTR hP' hLog'
    hK hδ hδ₁ hδe hm hm₂ hQ₀ hη hηε hQmax bLin c₀ s v₀ w hc₀ hs hv₀ hw
    Bg Γ₀ Γ Ebg Φ (Kflow*Real.exp 1) B hBase hCorr hMass hQ hSign hB hBmono hB₀ hRad
    hBR hRadSmall hInit (by rw [hvEq]; exact hODE) hFlow₁ (hFlowP.trans hPPow)
    (fun t => (hΦ t).1) (fun t => (hΦ t).2) hΓ₀ hΓ (hEbg (bLin+3)) hΓ₀Rep hAffΓ hAffE
    (by rw [hcEq,hvEq]; exact hBudget') (hSound.trans hPPow) (hTime.trans hPPow)
    (hRadius s w hw (fun t x => ⟨(hCorr t x).2.1,(hCorr t x).2.2.2.1⟩))
  rwa [hcEq,hvEq] at h

end ChaplyginBlowup.Acoustic
