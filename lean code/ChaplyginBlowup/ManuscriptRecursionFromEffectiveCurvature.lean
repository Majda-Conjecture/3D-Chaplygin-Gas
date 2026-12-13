import ChaplyginBlowup.ManuscriptFiniteInverseFromSlabCaps
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.FiniteFlowMassRangeFromFeedback
import ChaplyginBlowup.ManuscriptRecursionFixedPower
import ChaplyginBlowup.PhysicalJacobiDriftNorms

/-! The two manuscript radius conditions act on the same finite-time
Neumann solution. The energy inverse uses the unweighted lower bound.
The later weighted Jacobi estimate uses the half margin. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 28000000 in
/-- On the given physical slab, the feedback threshold is fixed before the
effective curvature is chosen. Both the unweighted energy cost used at radius
R and the later weighted Jacobi margin use that actual curvature bound. -/
theorem exists_manuscriptRecursion_of_effective_curvature
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ c₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧ 1 ≤ dHigh ∧
      ∀ {T : ℝ} (hT : 0 < T) {κeff : ℝ} (_hEffective : κ₀ ≤ κeff) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' →
        ∀ {cExt : ℝ}, 0 < cExt → (∀ t x, cExt ≤ c t x) →
        ∀ {CExt VExt KcExt KvExt : ℝ≥0}, (∀ t x, |c t x| ≤ CExt) → (∀ t x, ‖v t x‖ ≤ VExt) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ KcExt) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ KvExt) →
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        HasContinuousBoundedSpatialDerivativesTo 1
          (fun (t : Icc (0:ℝ) T) x => γ (t,x)) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^a₀ →
        let cap := (eLpNorm v' ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κeff⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ {m : ℕ}, bLin ≤ m →
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (bLin+4)) (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        HasTimeL2SpatialWeakDerivativesTo m src →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (bLin+3)) (fun l => Γ l t)) →
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ 2*Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
          (v' (t,X (t,x))) (Icc 0 T) (t:ℝ)) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => v' (z.1,x)) z.2) I) →
        (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => v' (t,x))) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => c' (z.1,x)) z.2) I) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
        ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → Kflow ≤ Plo^a₀ → Lvel ≤ Plo^a₀ →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm β ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => β z • velocityJacobian v' z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρ v'
        HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : Icc (0:ℝ) T) x => c' (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => velocityJacobian e (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => directional (1,0) v' (t,x)) →
        (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
        (∀ t, HasSpatialWeakDerivativesTo (max m (bLin+2)) (fun l => Ebg l t)) →
        (∀ t, (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (top : PhysicalInverseSpatialReadout S Yac m) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            SameSolutionManuscriptRecursion S Yac Plo dHigh bLin m src Bg Γ Ebg ∧
            (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
              Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
              Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                  manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨kRange,hkRange,hStateMass⟩ := exists_state_mass_power_of_feedback hd hD hInv
  obtain ⟨ε,C,dStep,hε,hC,hdStep,hRun⟩ :=
    exists_manuscriptWeightedInverseOutput_on_physical_slab
      basis hd hD hν hSub hInv hκ₀ hc₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,kRange*dStep,hε,hC,hdStep.trans (Nat.le_mul_of_pos_left dStep hkRange),?_⟩
  intro T hT κeff hEffective c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv cExt hcExt hExtMin CExt VExt KcExt KvExt hExtC hExtV hExtKc hExtKv hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad hGammaPath Bγ hγmax K M Kd
    B hBm hMono hB hDt hDx hDens hEnv r n Rγ hn hγint ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ m hbm Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaS hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    Kflow Lvel hKflow hLvel hKflowP hLvelP hKF hKG hGrad β βmax Cβ hCurvEff hDrift e hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  have hCap₀ : 0 ≤ cap := ENNReal.toReal_nonneg.trans (le_add_of_nonneg_right
    ((inv_nonneg.mpr hd.le).trans (le_max_right _ _)))
  have hvMem : MemLp v' ⊤ σ :=
    memLp_top_of_bound mv.aestronglyMeasurable (VExt:ℝ) (Eventually.of_forall fun z => hExtV z.1 z.2)
  have hCapWeight := physicalWeightBound_of_state_and_velocity_essSup (c := c') (v := v') hd
    (fun t ht x => ⟨(hRange t ht x).1,(hRange t ht x).2.1⟩) hvMem
  have hInterior : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U :=
    fun z hz => hIU ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨hβ,hβJac⟩ := jacobiDrift_ae_le_slab_norms (a := aWt)
    (zero_lt_one.trans_le hR) hU hVs hInterior
    (Eventually.of_forall fun z => hExtV z.1 z.2)
    (Eventually.of_forall fun z => (show ‖velocityJacobian v' z‖ ≤ (KvExt:ℝ) from hExtKv z.1 z.2))
  have hMargins := jacobi_margins_of_manuscript_drift hT.le hInv hγint
    (show 0 ≤ βmax from lpNorm_nonneg) (show 0 ≤ Cβ from lpNorm_nonneg)
    (le_refl κeff) hCurvEff hDrift
  have hRaised : Plo ≤ Plo^kRange := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hPlo) hkRange
  have hCap : Plo^a₀ ≤ (Plo^kRange)^a₀ := pow_le_pow_left₀ (zero_le_two.trans hPlo) hRaised _
  have liftLow {x : ℝ} (hx : x ≤ Plo^a₀) := hx.trans hCap
  have hLow := hBgLo.trans (mul_le_mul_of_nonneg_left hCap (by norm_num : (0:ℝ) ≤ 2))
  have hρ (z : SpaceTime) : 0 < ρ z := inv_pos.mpr (hcExt.trans_le (hExtMin z.1 z.2))
  have hρJoint : ContDiffOn ℝ 2 ρ U := hCs.inv fun z _ => (hcExt.trans_le (hExtMin z.1 z.2)).ne'
  have hInitMass (x : Space) : ρ (0,x) ∈ Icc D⁻¹ d⁻¹ := by
    have h := hRange 0 ⟨le_rfl,hT.le⟩ x
    exact ⟨(inv_le_inv₀ (hd.trans_le hD) (hd.trans_le h.1)).mpr h.2.1,
      (inv_le_inv₀ (hd.trans_le h.1) hd).mpr h.1⟩
  have hMass := lagrangianMass_bounds_of_finite_flow_feedback hT.le (inv_pos.mpr (hd.trans_le hD))
    hInv hO hU hX hVs hρJoint (fun z _ => hρ z) hMap hFlow hX₀ hIO hInitMass
    (fun l hl => hGammaPath l (hl.trans (by decide))) hγint
  have hRanges (t : Icc (0:ℝ) T) (x : Space) :=
    hStateMass hPlo (show c t x ∈ Icc d D from ⟨(hRange t t.property x).1,(hRange t t.property x).2.1⟩)
      (hMass t x)
  have hJac : ∀ z ∈ I, ‖velocityJacobian X z‖ ≤ Kflow ∧ ‖inverseFlowJacobian X z‖ ≤ Kflow := by
    simpa only [hΦ] using flowJacobian_bounds_of_forward_inverse_essSup (zero_le_one.trans hKflow) Φ
      (fun t => by simpa only [hΦ] using hXs t) (fun t => by simpa only [hΨ] using hYs t)
      (fun t => by simpa only [hΦ] using hKF t) (fun t => by simpa only [hΨ] using hKG t)
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hPhysical,Yac,H,top,Z,hSame,hH,hLabel,hMom,hRec,
    hTop,hRep,hActualRep,hInit,hBound⟩ :=
    hRun hT hEffective
      (fun k ell βmax Cβ => κeff ≤ 1-k*ell^2 ∧ κeff/2 ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2)
      (fun _ _ _ _ _ _ _ h => h)
      c v X Y O U hc hv hCs hVs hSpatial mc mv hcExt hExtMin hExtC hExtV hExtKc hExtKv hMin
    hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs (fun t ht => hYs ⟨t,Ioo_subset_Icc_self ht⟩)
    hKγ hKcurv hk hCurv hQuad hGammaPath hγmax B hBm hMono hB hDt hDx hDens hEnv hn hγint
    (hPlo.trans hRaised) haWt hAW hR hTR (liftLow hTime) hCap₀ hCapWeight hSmall (liftLow haInv) (liftLow hbCap) (liftLow hκInv) (liftLow hExp) (liftLow hKvCap) (liftLow hKdCap)
    (liftLow hCCap) (liftLow hMinCap) (liftLow hPCap) (liftLow hC₀Cap) (liftLow hMCap) (liftLow hKCap) (liftLow hKγCap) (liftLow hellCap) hbm Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
    hGammaS (fun t x => (hRanges t x).1) hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    hKflow hLvel (liftLow hKflowP) (liftLow hLvelP) (fun z hz => (hJac z hz).1) (fun z hz => (hJac z hz).2) hGrad (fun t x => (hRanges t x).2) lpNorm_nonneg lpNorm_nonneg
    hβ hβJac hMargins hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  refine ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hPhysical,Yac,H,top,Z,hSame,hH,hLabel,hMom,
    hRec.of_parameter_power (zero_le_two.trans hPlo) hkRange,hTop,hRep,hActualRep,hInit,
    hBound.trans (mul_le_mul_of_nonneg_right
      (manuscript_cost_of_parameter_power (zero_le_two.trans hPlo) (x := ((m:ℝ)+1)^5)
        (by positivity) hkRange dStep ((m+1)^2)) ?_)⟩
  have hBgPos : 0 ≤ manuscriptBackgroundSobolevNorm m Bg Γ Ebg := by
    unfold manuscriptBackgroundSobolevNorm
    positivity
  have hSource (s : ℕ) := mul_nonneg Sobolev.angularFourierFactor_pos.le
    (weightedInverseSourceSobolevNorm_nonneg src s)
  exact add_nonneg (hSource m) (mul_nonneg hBgPos (hSource bLin))

end ChaplyginBlowup.Acoustic
