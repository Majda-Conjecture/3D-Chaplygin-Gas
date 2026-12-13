import ChaplyginBlowup.AcousticOriginalFiniteInverseFromBase
import ChaplyginBlowup.AcousticOriginalFixedInverseFromZero

/-! Apply the fixed-order and high-order estimates to the original
weighted energy solution, using its order-zero energy bound. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
/-- The actual derivative estimates and summation above the fixed base
are applied to the same solution that supplied the original energy bound.
The exponent used to bound the fixed base can be selected after the fixed
induction constants, independently of the original forcing and order. -/
theorem exists_manuscriptWeightedInverseOutput_of_original_zero_order_with_recursion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dZero : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ 1 ≤ d ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    1+T+T⁻¹ ≤ P^a₀ → T ≤ R → ∀ {m : ℕ}, b ≤ m →
    ∀ (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t))
    (_hCm : Measurable (Function.uncurry c)) (_hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (_hMin : 0 < cMin) (_hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (_hC : ∀ t x, |c t x| ≤ C) (_hV : ∀ t x, ‖v t x‖ ≤ V)
    (_hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (_hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (_hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (_hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (_hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (_hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s),
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    ∀ {β f f' : SpaceTime → ℝ} {F Jsource L : SpaceTime → Space}
      {Fjac : MassSlabL2 T (fun z => (c' z)⁻¹)}
      (J : OrdinaryJacobiSolution L v' (fun z => (c' z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c' v' f' Jsource)
      (zero : PhysicalInverseSpatialReadout J Y 0),
    MemLp f' 2 (labelSlabMeasure T) → MemLp Jsource 2 (labelSlabMeasure T) →
    let τ := timeMeasure T
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => c' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => v' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ (s : Ic) x, c' (s,x) ∈ Icc P⁻¹ P) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ I, ∀ x, alo ≤ c' (t,x) ∧ c' (t,x) ≤ ahi ∧ ‖v' (t,x)‖ ≤ ν*c' (t,x)) →
    (∀ t ∈ I, ∀ x, v' (t,-x) = -v' (t,x)) →
    ∀ (Benv : ℝ → ℝ) (b₀ : ℝ),
    (∀ t ∈ I, ∀ x, |timePartial c' (t,x)| ≤ Benv ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ Benv ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c' (t,y)) x‖ ≤ Benv ‖x‖ ∧
      ‖fderiv ℝ (fun y => v' (t,y)) x‖ ≤ Benv ‖x‖ ∧ ‖γ (t,x)‖ ≤ Benv ‖x‖) →
    Measurable Benv → AntitoneOn Benv (Ioi 0) → (∀ r, 0 ≤ Benv r) → (∀ r ≥ 0, Benv r ≤ b₀) →
    eLpNorm Benv 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm Benv 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    T*(eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal^(4/3:ℝ) ≤ Qmax →
    ∀ (B : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (s,x)-1,v' (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn I Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f J.velocity z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    IsMassSource τ ρ (fun z => weightedPressureBase a R v' J.velocity F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) Y.source →
    let src (k : ℕ) := weightedInverseSourceSobolevNorm X k
    zero.sobolevSize 0 ≤ P^dZero*src 0 →
    ∀ (Φ : ℝ → Space ≃ₜ Space), L = (fun z : SpaceTime => Φ z.1 z.2) →
    ∀ {Vphys : Set SpaceTime}, IsOpen Vphys → Ic ×ˢ (univ : Set Space) ⊆ Vphys →
    Measurable L → Measurable (fun z : SpaceTime => (Φ z.1).symm z.2) →
    ContDiffOn ℝ 2 v' Vphys → ContDiffOn ℝ 2 c' Vphys → (∀ y ∈ Vphys, 0 < c' y) →
    (∀ (t : Ic) x, HasDerivWithinAt (fun s => L (s,x)) (v' (t,L (t,x))) Ic (t:ℝ)) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v' (z.1,x)) z.2)
      (Ic ×ˢ (univ : Set Space))) →
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Ic) x => v' (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => c' (z.1,x)) z.2)
      (Ic ×ˢ (univ : Set Space))) →
    (∀ t : Ic, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), 0 < lagrangianMass L (Function.uncurry ρ) z) →
    (∀ x, L (0,x) = x) →
    ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel →
    Kflow ≤ P^a₀ → Lvel ≤ P^a₀ →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), ‖velocityJacobian L z‖ ≤ Kflow) →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), ‖inverseFlowJacobian L z‖ ≤ Kflow) →
    (∀ (t : Ic) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
    (∀ (t : Ic) x, lagrangianMass L (Function.uncurry ρ) (t,x) ∈ Icc P⁻¹ P) →
    let gamma := relativeMassResidual (Function.uncurry ρ) v'
    let weightDrift (y : SpaceTime) := ⟪v' y,conjugatingLogGradient a R y.2⟫
    let r := T/Real.pi*Real.exp ((∫ t, lpNorm (fun x => gamma (t,x)) ⊤
      (volume : Measure Space) ∂τ)/2)
    ∀ {κ k curvMax βmax Cβ : ℝ}, 0 < κ → 0 ≤ k → 0 ≤ curvMax → 0 ≤ βmax → 0 ≤ Cβ →
    κ⁻¹ ≤ P^a₀ → r ≤ P^a₀ →
    (∀ᵐ y ∂slabVolume T, ‖jacobiCurvature (Function.uncurry ρ) v' y‖ ≤ curvMax) →
    (∀ᵐ y ∂slabVolume T, |weightDrift y| ≤ βmax) →
    (∀ᵐ y ∂slabVolume T, ‖weightDrift y • velocityJacobian v' y‖ ≤ Cβ) →
    (∀ᵐ y ∂slabVolume T, ∀ q : Space,
      ⟪effectiveJacobiCurvature (Function.uncurry ρ) v' y q,q⟫ ≤ k*‖q‖^2) →
    κ ≤ 1-k*r^2-βmax*r-Cβ*r^2 →
    let e := momentumResidual (Function.uncurry ρ) v'
    (∀ t : Ic, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Ic) x => directional (1,0) v' (t,x)) →
    (∀ t ∈ I, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    (∀ t, HasSpatialWeakDerivativesTo (max m (b+2)) (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    MemLp (fun z : SpaceTime => conjugatingWeight a R z.2 • F z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T (Function.uncurry ρ)),
    solvesJacobiLabel L v' (Function.uncurry ρ) weightDrift Gweight 0 J.displacement →
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T (Function.uncurry ρ)] (fun z =>
      conjugatingWeight a R z.2 • F z+weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) →
    SameSolutionManuscriptRecursion J Y P d b m X B Γ E ∧
    (∃ (top : PhysicalInverseSpatialReadout J Y m) (Z : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ t : Ic, ∀ᵐ x ∂volume,
        Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
      acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
      Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
        P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)*
          (Sobolev.angularFourierFactor*src m+
            manuscriptBackgroundSobolevNorm m B Γ E*(Sobolev.angularFourierFactor*src b))) := by
  obtain ⟨δFixed,dFixed,hδFixed,hFixed⟩ :=
    exists_fixedWeightedInverseReadout_of_original_zero_order basis ha hab hν hsub hQmax b a₀ dZero hb
  let aHigh := max a₀ dFixed
  obtain ⟨δHigh,d,hδHigh,hd,hHigh⟩ :=
    exists_manuscriptWeightedInverseOutput_of_original_finite_drive_with_recursion basis ha hab hν hsub hQmax b aHigh hb
  let δ := min δFixed δHigh
  refine ⟨δ,d,lt_min hδFixed hδHigh,hd,?_⟩
  intro T a R P hT hR hP hα hTime hTR m hbm c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLvTime hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y zero hfDrive hJDrive τ I Ic ρ γ
    hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E X hB hΓ hBbase hΓbase hBLo hX hX₀ hMass hPressure src hZero
    Φ hL Vphys hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE hvJets hvWords hcJets hctS hMassPos hInit
    Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange gamma weightDrift r
    κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw
  have hEnvFixed := hEnv.trans (ENNReal.ofReal_le_ofReal (min_le_left δFixed δHigh))
  have hEnvHigh := hEnv.trans (ENNReal.ofReal_le_ofReal (min_le_right δFixed δHigh))
  have hBFixed (t : Ic) : HasSpatialWeakDerivativesTo (b+4) (fun j => B j t) :=
    fun l e hl => hB t l e (hl.trans_le (le_max_right _ _))
  have hΓFixed (t : Ic) : HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j t) :=
    fun l e hl => hΓ t l e (hl.trans_le (le_max_right _ _))
  have hEFixed (t : Ic) : HasSpatialWeakDerivativesTo (b+2) (fun j => E j t) :=
    fun l e hl => hE t l e (hl.trans_le (le_max_right _ _))
  have hEHigh (t : Ic) : HasSpatialWeakDerivativesTo m (fun j => E j t) :=
    fun l e hl => hE t l e (hl.trans_le (le_max_left _ _))
  have hXFixed : HasTimeL2SpatialWeakDerivativesTo b X :=
    fun l e hl => hX l e (hl.trans_le hbm)
  obtain ⟨base,hBase⟩ := hFixed hT hR hP hα hTime hTR c v hc hv hCm hVm hMin hLower
    hC hV hKc hKv hLc hLvTime hLdc hLdv J Y zero hfDrive hJDrive hγ hcS hvS hγS hRange hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnvFixed hB₄ hMoment B Γ E X hBFixed hΓFixed hBbase hΓbase hBLo
    hXFixed hX₀ hMass hPressure hZero Φ hL hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE
    hvJets hvWords hcJets hctS hMassPos hInit hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange
    hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    hvtS hvtPath hDecay hEFixed hErep hExt Gweight hWeighted hGw
  have hPHigh : P^a₀ ≤ P^aHigh := pow_le_pow_right₀ (one_le_two.trans hP) (le_max_left _ _)
  have hBaseHigh : base.sobolevSize b ≤ P^aHigh*src b :=
    hBase.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hP) (le_max_right _ _))
      (weightedInverseSourceSobolevNorm_nonneg X b))
  exact hHigh hT hR hP hα (hTime.trans hPHigh) hTR hbm c v hc hv hCm hVm hMin hLower
    hC hV hKc hKv hLc hLvTime hLdc hLdv J Y base hfDrive hJDrive hγ hcS hvS hγS hRange hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnvHigh hB₄ hMoment B Γ E X hB hΓ hBbase hΓbase (hBLo.trans hPHigh)
    hX hX₀ hMass hPressure hBaseHigh Φ hL hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE
    hvJets hvWords hcJets hctS hMassPos hInit hKf hLv (hKfP.trans hPHigh) (hLvP.trans hPHigh)
    hForward hBackward hGradVel hMassRange hκ hk hCurvMax hβmax hCβ
    (hκP.trans hPHigh) (hrP.trans hPHigh) hCurv hβraw hβJac hQuadratic hMargin
    hvtS hvtPath hDecay hEHigh hErep hExt Gweight hWeighted hGw

set_option maxRecDepth 7500 in
set_option maxHeartbeats 14000000 in
theorem exists_manuscriptWeightedInverseOutput_of_original_zero_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dZero : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    1+T+T⁻¹ ≤ P^a₀ → T ≤ R → ∀ {m : ℕ}, b ≤ m →
    ∀ (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t))
    (_hCm : Measurable (Function.uncurry c)) (_hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (_hMin : 0 < cMin) (_hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (_hC : ∀ t x, |c t x| ≤ C) (_hV : ∀ t x, ‖v t x‖ ≤ V)
    (_hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (_hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (_hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (_hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (_hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (_hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s),
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    ∀ {β f f' : SpaceTime → ℝ} {F Jsource L : SpaceTime → Space}
      {Fjac : MassSlabL2 T (fun z => (c' z)⁻¹)}
      (J : OrdinaryJacobiSolution L v' (fun z => (c' z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c' v' f' Jsource)
      (zero : PhysicalInverseSpatialReadout J Y 0),
    MemLp f' 2 (labelSlabMeasure T) → MemLp Jsource 2 (labelSlabMeasure T) →
    let τ := timeMeasure T
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => c' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => v' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ (s : Ic) x, c' (s,x) ∈ Icc P⁻¹ P) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ I, ∀ x, alo ≤ c' (t,x) ∧ c' (t,x) ≤ ahi ∧ ‖v' (t,x)‖ ≤ ν*c' (t,x)) →
    (∀ t ∈ I, ∀ x, v' (t,-x) = -v' (t,x)) →
    ∀ (Benv : ℝ → ℝ) (b₀ : ℝ),
    (∀ t ∈ I, ∀ x, |timePartial c' (t,x)| ≤ Benv ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ Benv ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c' (t,y)) x‖ ≤ Benv ‖x‖ ∧
      ‖fderiv ℝ (fun y => v' (t,y)) x‖ ≤ Benv ‖x‖ ∧ ‖γ (t,x)‖ ≤ Benv ‖x‖) →
    Measurable Benv → AntitoneOn Benv (Ioi 0) → (∀ r, 0 ≤ Benv r) → (∀ r ≥ 0, Benv r ≤ b₀) →
    eLpNorm Benv 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm Benv 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    T*(eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal^(4/3:ℝ) ≤ Qmax →
    ∀ (B : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (s,x)-1,v' (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn I Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f J.velocity z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    IsMassSource τ ρ (fun z => weightedPressureBase a R v' J.velocity F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) Y.source →
    let src (k : ℕ) := weightedInverseSourceSobolevNorm X k
    zero.sobolevSize 0 ≤ P^dZero*src 0 →
    ∀ (Φ : ℝ → Space ≃ₜ Space), L = (fun z : SpaceTime => Φ z.1 z.2) →
    ∀ {Vphys : Set SpaceTime}, IsOpen Vphys → Ic ×ˢ (univ : Set Space) ⊆ Vphys →
    Measurable L → Measurable (fun z : SpaceTime => (Φ z.1).symm z.2) →
    ContDiffOn ℝ 2 v' Vphys → ContDiffOn ℝ 2 c' Vphys → (∀ y ∈ Vphys, 0 < c' y) →
    (∀ (t : Ic) x, HasDerivWithinAt (fun s => L (s,x)) (v' (t,L (t,x))) Ic (t:ℝ)) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v' (z.1,x)) z.2)
      (Ic ×ˢ (univ : Set Space))) →
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Ic) x => v' (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => c' (z.1,x)) z.2)
      (Ic ×ˢ (univ : Set Space))) →
    (∀ t : Ic, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x))) →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), 0 < lagrangianMass L (Function.uncurry ρ) z) →
    (∀ x, L (0,x) = x) →
    ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel →
    Kflow ≤ P^a₀ → Lvel ≤ P^a₀ →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), ‖velocityJacobian L z‖ ≤ Kflow) →
    (∀ z ∈ Ic ×ˢ (univ : Set Space), ‖inverseFlowJacobian L z‖ ≤ Kflow) →
    (∀ (t : Ic) x, ‖velocityJacobian v' (t,x)‖ ≤ Lvel) →
    (∀ (t : Ic) x, lagrangianMass L (Function.uncurry ρ) (t,x) ∈ Icc P⁻¹ P) →
    let gamma := relativeMassResidual (Function.uncurry ρ) v'
    let weightDrift (y : SpaceTime) := ⟪v' y,conjugatingLogGradient a R y.2⟫
    let r := T/Real.pi*Real.exp ((∫ t, lpNorm (fun x => gamma (t,x)) ⊤
      (volume : Measure Space) ∂τ)/2)
    ∀ {κ k curvMax βmax Cβ : ℝ}, 0 < κ → 0 ≤ k → 0 ≤ curvMax → 0 ≤ βmax → 0 ≤ Cβ →
    κ⁻¹ ≤ P^a₀ → r ≤ P^a₀ →
    (∀ᵐ y ∂slabVolume T, ‖jacobiCurvature (Function.uncurry ρ) v' y‖ ≤ curvMax) →
    (∀ᵐ y ∂slabVolume T, |weightDrift y| ≤ βmax) →
    (∀ᵐ y ∂slabVolume T, ‖weightDrift y • velocityJacobian v' y‖ ≤ Cβ) →
    (∀ᵐ y ∂slabVolume T, ∀ q : Space,
      ⟪effectiveJacobiCurvature (Function.uncurry ρ) v' y q,q⟫ ≤ k*‖q‖^2) →
    κ ≤ 1-k*r^2-βmax*r-Cβ*r^2 →
    let e := momentumResidual (Function.uncurry ρ) v'
    (∀ t : Ic, ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Ic) x => directional (1,0) v' (t,x)) →
    (∀ t ∈ I, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    (∀ t, HasSpatialWeakDerivativesTo (max m (b+2)) (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    MemLp (fun z : SpaceTime => conjugatingWeight a R z.2 • F z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T (Function.uncurry ρ)),
    solvesJacobiLabel L v' (Function.uncurry ρ) weightDrift Gweight 0 J.displacement →
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T (Function.uncurry ρ)] (fun z =>
      conjugatingWeight a R z.2 • F z+weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) →
    ∃ (top : PhysicalInverseSpatialReadout J Y m) (Z : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ t : Ic, ∀ᵐ x ∂volume,
        Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
      acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
      Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
        P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)*
          (Sobolev.angularFourierFactor*src m+
            manuscriptBackgroundSobolevNorm m B Γ E*(Sobolev.angularFourierFactor*src b)) := by
  obtain ⟨δ,d,hδ,_,hRun⟩ := exists_manuscriptWeightedInverseOutput_of_original_zero_order_with_recursion basis ha hab hν hsub hQmax b a₀ dZero hb
  refine ⟨δ,d,hδ,?_⟩
  intro T a R P hT hR hP hα hTime hTR m hbm c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLvTime hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y zero hfDrive hJDrive τ I Ic ρ γ
    hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E X hB hΓ hBbase hΓbase hBLo hX hX₀ hMass hPressure src hZero
    Φ hL Vphys hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE hvJets hvWords hcJets hctS hMassPos hInit
    Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange gamma weightDrift r
    κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw
  exact (hRun hT hR hP hα hTime hTR hbm c v hc hv hCm hVm hMin hLower
    hC hV hKc hKv hLc hLvTime hLdc hLdv J Y zero hfDrive hJDrive hγ hcS hvS hγS hRange hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment B Γ E X hB hΓ hBbase hΓbase hBLo
    hX hX₀ hMass hPressure hZero Φ hL hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE
    hvJets hvWords hcJets hctS hMassPos hInit hKf hLv hKfP hLvP
    hForward hBackward hGradVel hMassRange hκ hk hCurvMax hβmax hCβ
    hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw).2

end ChaplyginBlowup.Acoustic
