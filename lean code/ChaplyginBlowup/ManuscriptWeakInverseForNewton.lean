import ChaplyginBlowup.ManuscriptAllOrderInverseFromPhysicalLowBudget
import ChaplyginBlowup.ClosedParticleFlowBudgetTransfer

/-! Use the prescribed low budget on the initialized trial flow and
select the one Chapter 3 inverse needed by the Newton estimates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 50000000 in
theorem exists_manuscriptWeakInverseForNewton
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (_hdLow : 1 ≤ dLow) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (cₚ : SpaceTime → ℝ) (vₚ : SpaceTime → Space),
        let I := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        ∀ (_sound : ClosedBackgroundSobolevPath hT cₚ 1) (_vel : ClosedBackgroundSobolevPath hT vₚ 0),
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => cₚ (t,x))) →
        ContDiff ℝ 2 vₚ →
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => vₚ (t,x))) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ ν*cₚ (t,x)) →
        (∀ t ∈ Ioo 0 T, ∀ x, vₚ (t,-x) = -vₚ (t,x)) →
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧
          ‖fderiv ℝ (fun y => vₚ (t,y)) x‖ ≤ B ‖x‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        n ≤ ENNReal.ofReal ε →
        ∀ Xref Yref : SpaceTime → Space,
        (∀ x, Xref (0,x) = x) →
        (∀ (t : Icc (0:ℝ) T) x,
          HasDerivWithinAt (fun s => Xref (s,x)) (vₚ (t,Xref (t,x))) (Icc 0 T) (t:ℝ)) →
        (∀ t ∈ Icc (0:ℝ) T, ∀ x, Xref (t,Yref (t,x)) = x) →
        ∃ c' : SpaceTime → ℝ, EqOn c' cₚ I ∧
        ∀ {κeff : ℝ}, κ₀ ≤ κeff →
        let a := D⁻¹
        let b := d⁻¹
        let ρₚ (z : SpaceTime) := (cₚ z)⁻¹
        let γ := relativeMassResidual ρₚ vₚ
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let P := massEstimateConstant
        let C₀ : ℝ≥0 := ⟨D,hd.le.trans hD⟩
        let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian vₚ) ⊤ (slabVolume T),lpNorm_nonneg⟩
        let Kγ := lpNorm γ ⊤ (slabVolume T)
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρₚ vₚ z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρₚ vₚ z q,q⟫ ≤ k*‖q‖^2) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian vₚ z‖+|γ z| ≤ B ‖z.2‖) →
        let Rγ := ∫ t in 0..T, Bγ t
        Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((d^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^dLow →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (cₚ (t,x)-1,vₚ (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        ENNReal.ofReal (1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
          Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
          eLpNorm (momentumResidual ρₚ vₚ) ⊤ (slabVolume T) ≤ ENNReal.ofReal (Plo^dLow) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^dLow →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Xref (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Yref (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        let βₚ (z : SpaceTime) := ⟪vₚ z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm βₚ ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => βₚ z • velocityJacobian vₚ z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρₚ vₚ
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        ∃ (Dsrc : SlabEnergy T) (L : SlabEnergy T →L[ℝ] Trace T EnergySpace)
          (Z : List Space → Trace T EnergySpace),
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, cₚ (t,-x) = cₚ (t,x)) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          IsWeakChaplyginPair T cₚ vₚ (fun z => (cₚ z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
          (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
            jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
          acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
          ∀ m, bLin ≤ m → Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
            Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
              (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                  (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,hCall⟩ :=
    exists_allOrderManuscriptWeightedInverse_from_physical_low_budget_with_reflection
      basis hd hD hν hSub hInv hκ₀ hQmax bLin hbLin dLow _hdLow
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvJoint hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
    Xref Yref hRefStart hRefODE hRefXY
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    hCall hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',hCS,?_⟩
  intro κeff hκ a b ρₚ γ τ σ P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  obtain ⟨hX,hY⟩ := closedParticleFlow_derivative_budget_of_same_velocity hT vₚ Xref X Yref Y hvJoint Pv
    hRefStart hX₀ hRefODE hODE hRefXY (fun t _ x => (hXY t x).2) hKF hKG
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,_,_,hRef,hPair,Yac,H,Z,_,_,_,_,hZ,hActual,hInit,hTop⟩ :=
    hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAW hR hTR hTime hSmall Bg hBg hBg₀
      src hSrcOrder hSrc hSrcMeas hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow hKflow hKflowP
      hX hY hCurvEff hDrift hE hE₀
  exact ⟨Dsrc,L,Z,hDsrc,hRef,hPair,hZ,hActual,hInit,fun m hm => (hTop m hm).choose_spec.2⟩

end ChaplyginBlowup.Acoustic
