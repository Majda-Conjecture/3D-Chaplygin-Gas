import ChaplyginBlowup.WeightedCoupledFiniteSoundSlab
import ChaplyginBlowup.ClosedSlabResidualEnvelope
import ChaplyginBlowup.WeightedInversePhysicalTraceIdentification
import ChaplyginBlowup.OriginalWeightedSourceMembership
import ChaplyginBlowup.FiniteSoundSlabFlowFamilies
import ChaplyginBlowup.AcousticOriginalFiniteInverseFromZero
import ChaplyginBlowup.AllOrderSpatialTrace

/-! Start the manuscript's finite-background recursion from the actual
weighted Neumann solve for the original source, with no separate base solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Interval Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 48000000 in
/-- The common inverse and its reflected operator retain the complete finite-order recursion for the same Jacobi and acoustic solution at every cutoff. -/
theorem exists_allOrderManuscriptWeightedInverse_on_physicalSlab_with_local_bounds_and_reflection_and_recursion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ c₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T κ κW : ℝ} (hT : 0 < T) (hEffective : κ₀ ≤ κ) (hκW : 0 < κW) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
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
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {Cg V₀ Kc Kg : ℝ≥0}, (∀ t x, |c t x| ≤ Cg) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kg) →
        ∀ {C₀ Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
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
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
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
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^a₀ →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → κW⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
        (∀ (t : Icc (0:ℝ) T) x, c' (t,x) ∈ Icc Plo⁻¹ Plo) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        (3:ℝ)^(bLin+3)*weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
          (v' (t,X (t,x))) (Icc 0 T) (t:ℝ)) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => v' (z.1,x)) z.2) I) →
        (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => v' (t,x))) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => c' (z.1,x)) z.2) I) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
        ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → Kflow ≤ Plo^a₀ → Lvel ≤ Plo^a₀ →
        (∀ z ∈ I, ‖velocityJacobian X z‖ ≤ Kflow) →
        (∀ z ∈ I, ‖inverseFlowJacobian X z‖ ≤ Kflow) →
        (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
        (∀ (t : Icc (0:ℝ) T) x, lagrangianMass X ρ (t,x) ∈ Icc Plo⁻¹ Plo) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∀ {βmax Cβ : ℝ}, 0 ≤ βmax → 0 ≤ Cβ →
        (∀ᵐ z ∂slabVolume T, |β z| ≤ βmax) →
        (∀ᵐ z ∂slabVolume T, ‖β z • velocityJacobian v' z‖ ≤ Cβ) →
        κ ≤ 1-k*ell^2 → κW ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2 →
        let e := momentumResidual ρ v'
        HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : Icc (0:ℝ) T) x => c' (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => velocityJacobian e (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => directional (1,0) v' (t,x)) →
        (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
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
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c t (-x) = c t x) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              SameSolutionManuscriptRecursion S Yac Plo dHigh bLin m src Bg Γ Ebg ∧
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨εZero,C,dZero,hεZero,hC,hZero⟩ :=
    exists_weightedCoupledZeroOrderReadout_on_physical_slab_with_reflection a₀ hd hD hν hSub hInv hκ₀ hc₀
  obtain ⟨δ,dHigh,hδ,_,hHigh⟩ :=
    exists_manuscriptWeightedInverseOutput_of_original_zero_order_with_recursion basis hd hD hν hSub hQmax bLin a₀ dZero hbLin
  let ε := min εZero δ
  refine ⟨ε,C,dHigh,lt_min hεZero hδ,hC,?_⟩
  intro T κ κW hT hEffective hκW c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv cExt hcExt hExtMin hMin
    Cg V₀ Kc Kg hCg hV₀ hKc hKg C₀ Kv hC₀ hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad hGammaPath Bγ hγmax K M Kd
    B hBm hMono hB hDt hDx hDens hEnv r n Rγ hn hγint ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hCap hCapBound hSmall haInv hbCap hκInv hκWInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaS hCRange hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    Kflow Lvel hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange β βmax Cβ hβmax hCβ
    hβ hβJac hMarginZero hMargin e hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  have hεL : n ≤ ENNReal.ofReal εZero := hn.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hεH : n ≤ ENNReal.ofReal δ := hn.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hB₁ : eLpNorm B 1 r ≤ ENNReal.ofReal δ :=
    (le_add_of_nonneg_right (by positivity)).trans hεH
  have hB₄ : eLpNorm B 4 r ≠ ⊤ := by
    intro hInf
    have hTotal : (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r ≤ ENNReal.ofReal εZero :=
      (le_add_of_nonneg_left (by positivity)).trans hεL
    have hFac : (ENNReal.ofReal T)^(3/4:ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top).ne'
    rw [hInf,ENNReal.mul_top hFac] at hTotal
    exact ENNReal.ofReal_ne_top (top_unique hTotal)
  have hTinv : T⁻¹ ≤ Plo^a₀ := (by linarith only [hT.le] : T⁻¹ ≤ 1+T+T⁻¹).trans hTime
  have hTSqrt : Real.sqrt T ≤ Plo^a₀ := by
    have hBound : Real.sqrt T ≤ 1+T := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg T]⟩
    exact hBound.trans ((le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans hTime)
  obtain ⟨hf,hF⟩ := weightedSoundSource_memLp_of_timeSpatialRepresentative (a := aWt) (R := R)
    (src []) hSrcMeas hSrc
  obtain ⟨_,hBγ,hGamma,hRγ⟩ := massResidual_envelope_of_boundedSpatialPath (v := v') (ρ := ρ) hT.le (fun w hw => hGammaPath w (hw.trans (by decide)))
  have hPathGamma (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : |γ (flowLift X (t,x))| ≤ Bγ t :=
    hGamma t ht (X (t,x))
  have hBgZero (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 2 (fun j => Bg j t) :=
    hBg 2 t
  have hcPos (z : SpaceTime) : 0 < c' z := hcExt.trans_le (hExtMin z.1 z.2)
  obtain ⟨⟨flow⟩,⟨mass⟩⟩ := finiteSoundSlab_has_flow_and_mass_families hT hO hU hX hVs hCs
    (fun z _ => hcPos z) hMap hFlow hX₀ hIO hIU hXs
    (fun t => (hSpatial t t.property).2) (fun t => (hSpatial t t.property).1) hGammaS hESmooth
    hGammaPath hEWords (hvWords 2) hcWords
    (zero_le_one.trans hKflow) (zero_le_one.trans hLvel) (inv_pos.mpr (zero_lt_two.trans_le hPlo))
    (fun t x => hV₀ t x) (fun t x => hForward (t,x) ⟨t.property,mem_univ _⟩)
    (fun t x => hInverse (t,x) ⟨t.property,mem_univ _⟩) hGrad (fun t x => (hMassRange t x).1)
  obtain ⟨hDensity,J,F₀,Q,Dsrc,E,L,hD,hD',hL,hReflection,hInitial,hPhysical,Yac,H,base,hSame,hFmem,hJmem,hH,hLabel,hMom,hPress,
      hScalar,hBase⟩ :=
    hZero hT hEffective c v X Y O U hCs hVs hSpatial mc mv hcPos hMin
      hC₀ (fun t _ x => hV₀ t x) (fun t _ x => hKc t x) hKv
      hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass hKγ hKcurv hk hCurv hQuad
      Bγ hBγ hPathGamma hγmax B hBm hMono hB hDt hDx hDens hEnv hεL hγint hMarginZero
      hPlo haWt (zero_lt_one.trans_le hR) hCap hCapBound hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBgZero hBg₀ src hSrc hf hF
  let γa (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
  have hγEq : γ = γa := funext fun z => relativeMassResidual_inv_sound_of_ne_zero (hcPos z).ne'
  have hInterior : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U := fun z hz => hIU ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hOi : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hγCont : ContinuousOn γa (Ioo 0 T ×ˢ (univ : Set Space)) := by
    rw [← hγEq]
    exact (relativeMassResidual_contDiffOn_one_of_two hOi ((hCs.mono hInterior).inv
      (fun z _ => (hcPos z).ne')) (hVs.mono hInterior) (fun z _ => inv_ne_zero (hcPos z).ne')).continuousOn
  have hDxHigh (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      ‖fderiv ℝ (fun y => c' (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v' (t,y)) x‖ ≤ B ‖x‖ ∧ ‖γa (t,x)‖ ≤ B ‖x‖ := by
    rw [← hγEq]
    exact ⟨(hDx t ht x).1,(hDx t ht x).2,hGammaRad t ht x⟩
  let D' := Dsrc+E (L Dsrc)
  let S := J (Q D')
  have hBounds (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) := hRange t (Ioo_subset_Icc_self ht) x
  have hMassPos (z : SpaceTime) (hz : z ∈ I) : 0 < lagrangianMass X ρ z :=
    (inv_pos.mpr (zero_lt_two.trans_le hPlo)).trans_le ((hMassRange ⟨z.1,hz.1⟩ z.2).1)
  have hElli : ell = T/Real.pi*Real.exp ((∫ t, Bγ t ∂τ)/2) := by
    change T/Real.pi * Real.exp ((∫ t in 0..T, Bγ t)/2) = _
    rw [hRγ]
  have hγSpatial (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => γa (t,x)) := by
    rw [← hγEq]
    exact hGammaS t
  have hΓA (t : Icc (0:ℝ) T) : (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γa (t,x) := by
    rw [← hγEq]
    exact hΓ₀ t
  have hScalarA : WeakBalanceOn (Ioo 0 T) Yac.state.p
      (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
      (fun z => weightedScalarBase aWt R c' f S.velocity z+
        weightedScalarOperator aWt R c' γa v' z (Yac.state.p z,Yac.state.q z)) := by
    rw [← hγEq]
    exact hScalar
  have hPressA : IsMassSource τ (fun t x => ρ (t,x))
      (fun z => weightedPressureBase aWt R v' S.velocity Fext γa z+
        weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source := by
    rw [← hγEq]
    exact hPress
  have hFSlab : MemLp (fun z : SpaceTime => χ z.2 • Fext z) 2 (slabVolume T) := by
    rw [slabVolume_eq_prod]
    exact hF
  let W := jointEnergyTrace hT.le (L Dsrc)
  have hAll (m : ℕ) (hbm : bLin ≤ m) :
      ∃ (top : PhysicalInverseSpatialReadout S Yac m) (Z : List Space → Trace T EnergySpace),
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
    obtain ⟨hRec,top,Z,hTop,hRep,hInit,hBound⟩ :=
      hHigh hT hR hPlo hAW hTime hTR hbm c v hc hv mc mv hcExt hExtMin hCg hV₀ hKc hKg hLc hLv hLdc hLdv
        S Yac base hFmem hJmem hγCont (fun t => (hSpatial t t.property).1) (fun t => (hSpatial t t.property).2)
        hγSpatial hCRange hDensity hBounds hOdd B b₀ hDt hDxHigh hBm hMono hB hB₀ hB₁ hB₄ hMoment
        Bg Γ Ebg src (hBg _) (hΓ _) hBg₀ hΓA hBgLo (hSrcOrder m) hSrc hScalarA hPressA hBase
        Φ hΦ hU hIU hXm (hΨ ▸ hYm) hVs hCs (fun z _ => hcPos z) hODE hvJets hvWords hcJets hcRate hMassPos hX₀
        hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange hκW hk hKcurv hβmax hCβ hκWInv
        (hElli ▸ hellCap) hCurv hβ hβJac hQuad (hElli ▸ hMargin) hvRate hvRateWords hDecay (hE _) hE₀
        hFSlab H hLabel hH
    have hActualRep := top.totalSoundTrace_ae (Z []) (L Dsrc) (fun t _ x => (hcPos (t,x)).ne') hRep hSame
    exact ⟨top,Z,hRec,hTop,hRep,hActualRep,hInit,hBound⟩
  choose top A hRec hA using hAll
  let U₀ := A bLin le_rfl []
  have hEq (m : ℕ) (hm : bLin ≤ m) : A m hm [] = U₀ := by
    apply jointEnergyTrace_injective hT
    apply Lp.ext
    apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(hA m hm).2.2.1,(hA bLin le_rfl).2.2.1] with t ht ht₀
    filter_upwards [ht,ht₀] with x hx hx₀
    exact hx.trans hx₀.symm
  obtain ⟨Z,hZ₀,hZ,hAgree⟩ := exists_allOrderSpatialTrace_of_common_base U₀ A
    (fun m hm => (hA m hm).1) hEq
  refine ⟨J,F₀,Q,Dsrc,E,L,hD,hD',hL,hReflection,hPhysical,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,?_,?_,?_⟩
  · rw [hZ₀]
    exact (hA bLin le_rfl).2.2.1
  · rw [hZ₀]
    exact (hA bLin le_rfl).2.2.2.1
  · intro m hm
    refine ⟨top m hm,hRec m hm,?_,?_⟩
    · rw [hAgree m hm [] (by simp)]
      exact (hA m hm).2.1
    · rw [spatialSobolevTraceSize_congr_of_eq_words (hAgree m hm)]
      exact (hA m hm).2.2.2.2

set_option maxRecDepth 7500 in
set_option maxHeartbeats 48000000 in
/-- The finite-background construction starts the zero-order problem once.
The threshold is uniform above the fixed margin `κ₀`. At each physical
background the base energy solve and prescribed radius use `κ`.
The weighted high-order displacement
uses `κW` on the same solution. The constants in the prescribed radius
are bounded on the physical slab. The high-order construction uses its
auxiliary globally bounded extension. At every order the estimates are read
on that velocity and acoustic field. Weak derivative uniqueness gives one joint Sobolev trace array. -/
theorem exists_allOrderManuscriptWeightedInverse_on_physicalSlab_with_local_bounds_and_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ c₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T κ κW : ℝ} (hT : 0 < T) (hEffective : κ₀ ≤ κ) (hκW : 0 < κW) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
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
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {Cg V₀ Kc Kg : ℝ≥0}, (∀ t x, |c t x| ≤ Cg) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kg) →
        ∀ {C₀ Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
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
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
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
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^a₀ →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → κW⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
        (∀ (t : Icc (0:ℝ) T) x, c' (t,x) ∈ Icc Plo⁻¹ Plo) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        (3:ℝ)^(bLin+3)*weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
          (v' (t,X (t,x))) (Icc 0 T) (t:ℝ)) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => v' (z.1,x)) z.2) I) →
        (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => v' (t,x))) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => c' (z.1,x)) z.2) I) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
        ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → Kflow ≤ Plo^a₀ → Lvel ≤ Plo^a₀ →
        (∀ z ∈ I, ‖velocityJacobian X z‖ ≤ Kflow) →
        (∀ z ∈ I, ‖inverseFlowJacobian X z‖ ≤ Kflow) →
        (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
        (∀ (t : Icc (0:ℝ) T) x, lagrangianMass X ρ (t,x) ∈ Icc Plo⁻¹ Plo) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∀ {βmax Cβ : ℝ}, 0 ≤ βmax → 0 ≤ Cβ →
        (∀ᵐ z ∂slabVolume T, |β z| ≤ βmax) →
        (∀ᵐ z ∂slabVolume T, ‖β z • velocityJacobian v' z‖ ≤ Cβ) →
        κ ≤ 1-k*ell^2 → κW ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2 →
        let e := momentumResidual ρ v'
        HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : Icc (0:ℝ) T) x => c' (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => velocityJacobian e (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => directional (1,0) v' (t,x)) →
        (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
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
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c t (-x) = c t x) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_on_physicalSlab_with_local_bounds_and_reflection_and_recursion
    basis hd hD hν hSub hInv hκ₀ hc₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T κ κW hT hEffective hκW c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv cExt hcExt hExtMin hMin
    Cg V₀ Kc Kg hCg hV₀ hKc hKg C₀ Kv hC₀ hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad hGammaPath Bγ hγmax K M Kd
    B hBm hMono hB hDt hDx hDens hEnv r n Rγ hn hγint ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hCap hCapBound hSmall haInv hbCap hκInv hκWInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaS hCRange hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    Kflow Lvel hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange β βmax Cβ hβmax hCβ
    hβ hβJac hMarginZero hMargin e hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  obtain ⟨J,F₀,Q,Dsrc,E,L,hD,hD',hL,hReflection,hPhysical,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,hRows⟩ :=
    h hT hEffective hκW c v X Y O U hc hv hCs hVs hSpatial mc mv hcExt hExtMin hMin
      hCg hV₀ hKc hKg hC₀ hKv hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
      hKγ hKcurv hk hCurv hQuad hGammaPath hγmax B hBm hMono hB hDt hDx hDens hEnv hn hγint
      hPlo haWt hAW hR hTR hTime hCap hCapBound hSmall haInv hbCap hκInv hκWInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaS hCRange hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
      hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange hβmax hCβ hβ hβJac hMarginZero hMargin
      hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  refine ⟨J,F₀,Q,Dsrc,E,L,hD,hD',hL,hReflection,hPhysical,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,?_⟩
  intro m hm
  obtain ⟨top,_,hTrace,hBound⟩ := hRows m hm
  exact ⟨top,hTrace,hBound⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 48000000 in
/-- The finite-background construction starts the zero-order problem once.
The threshold is uniform above the fixed margin `κ₀`. At each physical
background the base energy solve and prescribed radius use `κ`.
The weighted high-order displacement
uses `κW` on the same solution. The constants in the prescribed radius
are bounded on the physical slab. The high-order construction uses its
auxiliary globally bounded extension. At every order the estimates are read
on that velocity and acoustic field. Weak derivative uniqueness gives one joint Sobolev trace array. -/
theorem exists_allOrderManuscriptWeightedInverse_on_physicalSlab_with_local_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ c₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T κ κW : ℝ} (hT : 0 < T) (hEffective : κ₀ ≤ κ) (hκW : 0 < κW) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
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
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {Cg V₀ Kc Kg : ℝ≥0}, (∀ t x, |c t x| ≤ Cg) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kg) →
        ∀ {C₀ Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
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
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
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
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^a₀ →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → κW⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
        (∀ (t : Icc (0:ℝ) T) x, c' (t,x) ∈ Icc Plo⁻¹ Plo) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        (3:ℝ)^(bLin+3)*weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
          (v' (t,X (t,x))) (Icc 0 T) (t:ℝ)) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => v' (z.1,x)) z.2) I) →
        (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => v' (t,x))) →
        (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => c' (z.1,x)) z.2) I) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
        ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → Kflow ≤ Plo^a₀ → Lvel ≤ Plo^a₀ →
        (∀ z ∈ I, ‖velocityJacobian X z‖ ≤ Kflow) →
        (∀ z ∈ I, ‖inverseFlowJacobian X z‖ ≤ Kflow) →
        (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
        (∀ (t : Icc (0:ℝ) T) x, lagrangianMass X ρ (t,x) ∈ Icc Plo⁻¹ Plo) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∀ {βmax Cβ : ℝ}, 0 ≤ βmax → 0 ≤ Cβ →
        (∀ᵐ z ∂slabVolume T, |β z| ≤ βmax) →
        (∀ᵐ z ∂slabVolume T, ‖β z • velocityJacobian v' z‖ ≤ Cβ) →
        κ ≤ 1-k*ell^2 → κW ≤ 1-k*ell^2-βmax*ell-Cβ*ell^2 →
        let e := momentumResidual ρ v'
        HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : Icc (0:ℝ) T) x => c' (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => velocityJacobian e (t,x)) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
        HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => directional (1,0) v' (t,x)) →
        (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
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
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_on_physicalSlab_with_local_bounds_and_reflection
    basis hd hD hν hSub hInv hκ₀ hc₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T κ κW hT hEffective hκW c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv cExt hcExt hExtMin hMin
    Cg V₀ Kc Kg hCg hV₀ hKc hKg C₀ Kv hC₀ hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad hGammaPath Bγ hγmax K M Kd
    B hBm hMono hB hDt hDx hDens hEnv r n Rγ hn hγint ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hCap hCapBound hSmall haInv hbCap hκInv hκWInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaS hCRange hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    Kflow Lvel hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange β βmax Cβ hβmax hCβ
    hβ hβJac hMarginZero hMargin e hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  obtain ⟨J,F₀,Q,Dsrc,E,L,hD,hD',hL,_,hPhysical,hRest⟩ :=
    h hT hEffective hκW c v X Y O U hc hv hCs hVs hSpatial mc mv hcExt hExtMin hMin
      hCg hV₀ hKc hKg hC₀ hKv hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
      hKγ hKcurv hk hCurv hQuad hGammaPath hγmax B hBm hMono hB hDt hDx hDens hEnv hn hγint
      hPlo haWt hAW hR hTR hTime hCap hCapBound hSmall haInv hbCap hκInv hκWInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaS hCRange hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
      hKflow hLvel hKflowP hLvelP hForward hInverse hGrad hMassRange hβmax hCβ hβ hβJac hMarginZero hMargin
      hcWords hESmooth hEWords hvRate hvRateWords hDecay hE hE₀
  exact ⟨J,F₀,Q,Dsrc,E,L,hD,hD',hL,hPhysical,hRest⟩

end ChaplyginBlowup.Acoustic
