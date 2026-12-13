import ChaplyginBlowup.PreparedPacketCompleteChildFromCommonCost
import ChaplyginBlowup.PreparedPacketCompleteChildFrequencyGate

/-! The common-radius Newton correction of the measured general-layer
finite sum, at the same prescribed frequency used for its history. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz Angle

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
/-- Fix the solver and low physical allowance before the retained order.
At the prescribed frequency, derive the graph and flow gates, choose the
common radius, and use Lemma 5.5 on the actual finite sum. -/
theorem exists_preparedPacket_completeChild_at_prescribedFrequency
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax d D ν : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) :
    let Btrial := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    ∃ εsolver Csolver : ℝ, 0 < εsolver ∧ 0 < Csolver ∧
    ∀ q : ℕ,
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq Cflow : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ Cflow ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∀ {N : ℕ}, Nmin ≤ N → ∀ (degree : ℕ) {Cmajor E Λ Λrad Lhist : ℝ},
      1 ≤ Cmajor → 0 ≤ E → 0 ≤ Λ →
    ∃ Lpacket : ℝ, 1 ≤ Lpacket ∧
    ∀ {T freq a P₀ ε η Rprev Rmean : ℝ}
      (hT : 0 < T) (ha : 1 < a) (_ha' : |a| ≤ (3:ℝ)/2)
      (Φ : ℝ → Space ≃ₜ Space) {normal ampDir v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
      {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N (fun z => Φ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ)
      {Peak e Kparent Klead Ξ ΞA cost Kc ℓ Lphys Dₐ Dphase F F₁ Jold Pfast Dgraph B₀ B₁ B₂ S₀ S₁ S₂ : ℝ}
      (Jl J₂ : ℝ≥0) (l : Space →L[ℝ] ℝ) (parentEnvelope : ℝ → ℝ),
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    let U := M*Ξ
    let UA := M*ΞA
    let G := 1+Real.log freq
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let old (z : SpaceTime) : SoundState := (v₀ z,c₀ z)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
      (profileSoundFibre A) j t m
    let secondSound (z : SpaceTime) := 2*⟪normal z,velocityJacobian v₀ z (ampDir z)⟫/(c₀ z*‖normal z‖^2)
    let lead (z : SpaceTime) := leadingPacketEnthalpyHessian (normal z) 1
      (⟪normal z,velocityJacobian v₀ z (ampDir z)⟫*deriv f (freq*φ z))
    let r := (ℓ/2)*Lphys
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let Wrad := (ENNReal.ofReal T)^(3/4:ℝ)
    let budget (G : ℝ → ℝ) := eLpNorm G 1 μ+Wrad*eLpNorm G 4 μ
    let Bpkt := ENNReal.ofReal (2*r)+Wrad*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    1 ≤ Rmean → 0 < e → 0 < ε → d⁻¹ ≤ P₀ → D ≤ P₀ →
    ν*D+1 ≤ P₀ → Jold+Pfast+2 ≤ P₀ →
    1 ≤ ΞA → ΞA ≤ Ξ → 0 < freq → Lpacket*Ξ ≤ Real.log freq →
    0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) → Peak ≤ Real.exp U → P.CommonCostBound U UA →
    0 ≤ Lphys → 0 < r → 0 ≤ Dₐ → 0 ≤ Dphase → 0 ≤ F → 0 ≤ Jold → 0 ≤ Pfast →
    (0 ≤ Dgraph ∧ Dgraph ≤ Real.exp U) →
    (0 ≤ B₀ ∧ B₀ ≤ Real.exp U) → (0 ≤ B₁ ∧ B₁ ≤ Real.exp U) → (0 ≤ B₂ ∧ B₂ ≤ Real.exp U) →
    F ≤ Real.exp U → (0 ≤ F₁ ∧ F₁ ≤ Real.exp U) →
    (0 ≤ S₀ ∧ S₀ ≤ Real.exp U) → (0 ≤ S₁ ∧ S₁ ≤ Real.exp U) → (0 ≤ S₂ ∧ S₂ ≤ Real.exp U) →
    (0 ≤ Kparent ∧ 0 ≤ Klead ∧ Kparent*T^2/Real.pi^2 ≤ 1-4*η ∧ Klead*T^2/Real.pi^2 ≤ η/2) →
    (ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ Qmax ∧ 0 < η ∧ η < 1/8 ∧ κ₀ ≤ η ∧
      2 ≤ P₀ ∧ T ≤ P₀ ∧ Csolver ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧ massEstimateConstant ≤ P₀) →
    (Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276) →
    (d⁻¹ ≤ Real.exp (E*Ξ) ∧ e⁻¹ ≤ Real.exp (E*Ξ) ∧ P₀^276 ≤ Real.exp (E*Ξ)) →
    (T⁻¹ ≤ Real.exp (E*Ξ) ∧ ε⁻¹ ≤ Real.exp (E*Ξ) ∧ (1-ν)⁻¹ ≤ Real.exp (E*Ξ) ∧
      1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (E*Ξ)) →
    Real.log η⁻¹ ≤ Λ*Ξ → cost ≤ Lhist*Ξ →
    (∀ j ≤ 2, C j ≤ Real.exp U ∧ B j ≤ Real.exp U) →
    (∀ j ≤ 3, Hparent j ≤ Real.exp U) →
    (∀ j ≤ 2, Hψ j ≤ Real.exp U) →
    (T ≤ Real.exp U ∧ ‖l‖ ≤ Real.exp U ∧ (Jl:ℝ) ≤ Real.exp U ∧ (J₂:ℝ) ≤ Real.exp U) →
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ψ S →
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
    (∀ z ∈ S, d+2*e ≤ c₀ z ∧ c₀ z ≤ D-2*e ∧ ‖v₀ z‖+2*(1+ν)*e ≤ ν*c₀ z) →
    ClosedSlabFlowRegularity T X v₀ → (∀ x, Φ 0 x = x) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
    ContDiffOn ℝ ∞ ampDir S → ContDiff ℝ ∞ f →
    ((∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ Jl ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ Jl) ∧
      (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (Φ t : Space → Space) x‖ ≤ J₂) ∧
      (∀ (t : I) y, φ (t,X (t,y)) = l y) ∧
      (∀ (t : I) x, ⟪normal (t,x),ampDir (t,x)⟫ = 0) ) →
      (∀ z ∈ S, normal z ≠ 0) →
      (∀ z ∈ S, DifferentiableAt ℝ c₀ z ∧ DifferentiableAt ℝ v₀ z ∧ ‖fderiv ℝ c₀ z‖ ≤ Kc) →
      (∀ z ∈ Si, ‖velocityJacobian v₀ z‖ ≤ Jold) →
      (∀ z ∈ Si, ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dphase ∧
        |deriv f (freq*φ z)| *‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Pfast) →
      Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
      (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
      (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = secondSound z*normalizedPrimitive (2*Real.pi) f β) →
      (∀ (t : I) x, |secondSound (t,x)| ≤ B₀ ∧ ‖gradient (fun y => secondSound (t,y)) x‖ ≤ B₁ ∧
        ‖fderiv ℝ (gradient (fun y => secondSound (t,y))) x‖ ≤ B₂) →
      (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ Dgraph^i) →
      (∀ (t : I) x, |c₀ (t,x)| ≤ S₀ ∧ ‖gradient (fun y => c₀ (t,y)) x‖ ≤ S₁ ∧
        ‖fderiv ℝ (gradient (fun y => c₀ (t,y))) x‖ ≤ S₂) →
      (∀ (t : I) (x q : Space),
        ⟪fderiv ℝ (gradient (fun y : Space => (1-(c₀ (t,y))^2)/2)) x q,q⟫ ≤ Kparent*‖q‖^2) →
      (∀ (t : I) (x q : Space), ⟪lead (t,x) q,q⟫ ≤ Klead*‖q‖^2) →
      K ⊆ Metric.closedBall 0 (ℓ/2) →
      (∀ (t : I) y, ‖X (t,y)‖ ≤ Lphys*‖y‖) →
      Measurable parentEnvelope → AntitoneOn parentEnvelope (Ioi 0) → (∀ y, 0 ≤ parentEnvelope y) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ parentEnvelope ‖x‖) →
      budget parentEnvelope ≤ ENNReal.ofReal (ε/2) → ENNReal.ofReal (2*Pfast)*Bpkt ≤ ENNReal.ofReal (ε/8) →
      (F*Dₐ ≤ Real.exp U ∧ 1+Dphase ≤ Real.exp U ∧ d⁻¹ ≤ Real.exp U ∧
        ν*D ≤ Real.exp U ∧ Kc ≤ Real.exp U ∧ T ≤ Real.exp U ∧ 2*r ≤ Real.exp U ∧ Rmean ≤ Real.exp U ∧
        1+(a-1)⁻¹ ≤ Real.exp U ∧ 1+(4*a-1)⁻¹ ≤ Real.exp U) →
      Real.log (ε/8)⁻¹ ≤ Λrad*Ξ →
    cost ≤ (1/4:ℝ)*Real.log freq ∧
    ((2:ℝ)^(q+1)*(2:ℝ)^q)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3))/angularFourierFactor ≤ freq ∧
    (∀ {α : ℝ}, Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
      cost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq) ∧
    ∃ (hf : 1 ≤ freq) (Rcorr : ℝ) (hR : 1 ≤ Rcorr),
      Rprev ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ P₀^276 ∧
      PreparedPacketCompleteChildOnGraph (d := d) (D := D) (ν := ν) (Cinv := Cinv)
        (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
        G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z := by
  intro Btrial d₀ k₀ dLow
  obtain ⟨εsolver,Csolver,hεsolver,hCsolver,pick⟩ :=
    exists_completeChild_of_completedPrefix_uniformLowConstants basis hi hk₀ hQmax hd hD hν hν₁ bLin hLin
  obtain ⟨C₀,_,produce⟩ := exists_preparedPacket_completeChildOnGraph_of_commonCost
  refine ⟨εsolver,Csolver,hεsolver,hCsolver,?_⟩
  intro q b hb
  have hq : q+4 ≤ b := (show q+4 ≤ q+6 by omega).trans (le_max_left _ _)
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hNmin,estimate⟩ := pick q b hb hq
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hNmin,?_⟩
  intro N hN degree Cmajor E Λ Λrad Lhist hCmajor hE hΛ
  obtain ⟨Lpacket,hLpacket,gate⟩ :=
    @exists_preparedPacket_completeChildFrequencyGate Cmajor hCmajor b N degree q E Λ Λrad hE hΛ C₀ Lhist
  refine ⟨Lpacket,hLpacket,?_⟩
  intro T freq a P₀ ε η Rprev Rmean hT ha ha' Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ
    Peak e Kparent Klead Ξ ΞA cost Kc ℓ Lphys Dₐ Dphase F F₁ Jold Pfast Dgraph B₀ B₁ B₂ S₀ S₁ S₂
    Jl J₂ l parentEnvelope M U UA G I S Si Ω old X V Z J secondSound lead r μ Wrad budget Bpkt
    hRmean he hε hdP hDP hVP hJP hΞA hAΞ hFreq hLog hPeak hAmp hPeakU hCommon
    hL hr hDₐ hDphase hF hJold hFast hDgraph hB₀ hB₁ hB₂ hFbig hF₁ hS₀ hS₁ hS₂
    hSignedBudget hLow hRadii hOutside hFixed hηInv hHist hArrayCosts hParentCosts hTimeCosts hFlowCosts
    hOld hφ hn hψ hEquations hArrays hState hFlow hInit hFaces hAmpDir hfSmooth hFlowGeometry
    hNonzero hDiff hOldSpeed hWave hPeriod hMean hAngle hAngle' hSound hSoundJets hGraphJets hSoundBounds
    hSigned hLeading hK hDistortion hMeasure hMono hNonneg hParentRad hBudget hFastRad hCosts hInverse
  have equations := hEquations
  obtain ⟨_,_,_,_,hB,hHψ,hC,hHparent⟩ := equations
  have hCB : ∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U) :=
    fun j hj => ⟨⟨hC j hj,(hArrayCosts j hj).1⟩,hB j,(hArrayCosts j hj).2⟩
  have hParent : ∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U :=
    fun j hj => ⟨hHparent j hj,hParentCosts j hj⟩
  have hTime : ∀ j ≤ 2, 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U := fun j hj => ⟨hHψ j,hTimeCosts j hj⟩
  obtain ⟨hFour,hGraph,hDer,_,hMarginGate,hHistPay,hHistFixed,hAmpPay,hQuarter,hFreqMargins,hSolver,
    W,hW,hTW,hlW,hJlW,hJ₂W,hBflowW,hWsum,hWpay⟩ :=
    @gate T a Rmean Peak Ξ ΞA freq d e η P₀ cost ε ν Jold Pfast X normal K old φ amp
      (fun z => (f z.2 • ampDir z.1,0)) P hΞA hAΞ hFreq hLog hPeak hPeakU hCommon he hLow.2.2.1
      hηInv hHist hJold hFast hJP C B Hparent Hψ l Jl J₂ hCB hParent hTime hFlowCosts hOutside hFixed
  have hf₂ : 2 ≤ freq := (by norm_num : (2:ℝ) ≤ 4).trans hFour
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hCmajor N degree (N-2)
  have hΞ : 1 ≤ Ξ := hΞA.trans hAΞ
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hM hΞ
  have hAU : UA ≤ U := mul_le_mul_of_nonneg_left hAΞ (zero_le_one.trans hM)
  obtain ⟨hJac,hSecond,hLiner,hOrth⟩ := hFlowGeometry
  obtain ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,hExact⟩ :=
    @produce T freq a P₀ ε η Rprev Rmean d D ν Cinv κ₀ Qmax Csolver εsolver
      Btrial dLow Bphys γ Cq Dq Cflow q bLin b Nmin N hT hf₂ ha ha' hLin hb hNmin hN estimate
      Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e W Kparent Klead U UA Ξ M Λrad Kc ℓ Lphys
      Dₐ Dphase F F₁ Jold Pfast Dgraph B₀ B₁ B₂ S₀ S₁ S₂ Jl J₂ l parentEnvelope
      hRmean hd hν he hε hdP hDP hVP hJP hΞ hU hAU hPeakU hCommon le_rfl hL hr hDₐ hDphase hF hJold hFast
      hDgraph hB₀ hB₁ hB₂ hFbig hF₁ hS₀ hS₁ hS₂ hMarginGate hQuarter
      ⟨hFreqMargins.1,hFreqMargins.2,hSignedBudget⟩ hLow
      ⟨hRadii.1,hRadii.2,hSolver⟩
      ⟨zero_lt_one.trans_le hRmean,hPeak,hAmp,hGraph,hDer,hOld,hφ,hn,hψ⟩
      hEquations hArrays hArrayCosts hParentCosts hState hFlow hInit hFaces hAmpDir hfSmooth
      ⟨hJac,hSecond,hLiner,hOrth,hW,hTW,hlW,hJlW,hJ₂W,hBflowW,hWsum,hWpay⟩
      hNonzero hDiff hOldSpeed hWave hPeriod hMean hAngle hAngle' hSound hSoundJets hGraphJets hSoundBounds
      hSigned hLeading hK hDistortion hMeasure hMono hNonneg hParentRad hBudget hFastRad hCosts hInverse
  exact ⟨hHistPay,hHistFixed,hAmpPay,one_le_two.trans hf₂,Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,hExact⟩

end ChaplyginBlowup.Acoustic
