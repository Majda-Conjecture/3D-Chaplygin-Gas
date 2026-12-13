import ChaplyginBlowup.AcousticOriginalFiniteManuscriptOrderStep
import ChaplyginBlowup.AcousticSpatialWordsFromTensor
import ChaplyginBlowup.ManuscriptSameSolutionInverseOutput
import ChaplyginBlowup.AcousticClosedSoundBounds
import ChaplyginBlowup.WeightedVelocityFiniteFromOriginalSlabSourcesC2
import ChaplyginBlowup.AcousticOriginalResidualIdentity

/-! Combine the actual finite-time velocity and acoustic steps on the original
solution pair. The common fixed-base bound is used at both inputs. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

/-- The exact one-step estimate at all orders of a finite solve, using the
same actual predecessor, acoustic solution, velocity and displacement. -/
def SameSolutionManuscriptRecursion
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    (J : OrdinaryJacobiSolution X v ρ β Fjac) (Y : AcousticDriveSolution T hT c v f K)
    (P : ℝ) (d b m : ℕ) (Fext : List Space → TimeL2 T EnergySpace)
    (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) : Prop :=
  ∀ n, b ≤ n → n < m → ∀ prev : PhysicalInverseSpatialReadout J Y n,
    ∃ top : PhysicalInverseSpatialReadout J Y (n+1),
      top.manuscriptSize (n+1) ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4) *
        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm Fext (n+1)+
          prev.manuscriptSize n+manuscriptBackgroundSobolevNorm (n+1) B Γ E*
            (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm Fext b))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
/-- Starting with a fixed-order estimate of the original pair, recover the
velocity, corrected material rate and displacement at each higher order.
Apply the original finite-time acoustic and pressure estimates and sum the
resulting manuscript recurrence for the same physical solution. -/
theorem exists_manuscriptWeightedInverseOutput_of_original_finite_drive_with_recursion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ : ℕ) (hb : 5 ≤ b) :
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
      (base : PhysicalInverseSpatialReadout J Y b),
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
    let Bg (k : ℕ) := weightedInverseBackgroundSobolevNorm k B Γ E
    base.sobolevSize b ≤ P^a₀*src b →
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
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => E l t)) →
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
  obtain ⟨dVel,velocity⟩ :=
    AcousticDriveSolution.finiteWeightedVelocity_from_original_slab_sources_contDiffTwo basis b a₀ hb hν
  obtain ⟨δ,dStep,hδ,hStep⟩ :=
    PhysicalInverseSpatialReadout.exists_original_inverse_step_in_manuscript_norm_finite_background
      basis ha hab hν hsub hQmax b a₀ dVel hb
  let aBase := a₀+5
  let d := max aBase (dStep+5)+7
  refine ⟨δ,d,hδ,by dsimp only [d]; omega,?_⟩
  intro T a R P hT hR hP hα hTime hTR m hbm c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLvTime hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y base hfDrive hJDrive τ I Ic ρ γ
    hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E X hB hΓ hBbase hΓbase hBLo hX hX₀ hMass hPressure src Bg hBase
    Φ hL Vphys hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE hvJets hvWords hcJets hctS hMassPos hInit
    Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange gamma weightDrift r
    κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw
  subst L
  have hTP : 1+T ≤ P^a₀ := (le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans hTime
  have sqrt_le_one_add {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ 1+t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith only [ht,sq_nonneg t]⟩
  have hTs : Real.sqrt T ≤ P^a₀ := (sqrt_le_one_add hT.le).trans hTP
  have hTsi : (Real.sqrt T)⁻¹ ≤ P^a₀ := by
    rw [← Real.sqrt_inv]
    exact (sqrt_le_one_add (inv_nonneg.mpr hT.le)).trans
      ((by linarith only [hT.le] : 1+T⁻¹ ≤ 1+T+T⁻¹).trans hTime)
  have hΓEq (t : Ic) (x : Space) : gamma (t,x) = γ (t,x) :=
    relativeMassResidual_inv_sound_of_ne_zero (c := c') (v := v')
      (z := (t,x)) (hMin.trans_le (hLower t x)).ne'
  have hΓRel (t : Ic) : (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => gamma (t,x) :=
    (hΓbase t).mono fun x hx => hx.trans (hΓEq t x).symm
  have hcClosed : ContDiffOn ℝ 1 c' (Ic ×ˢ (univ : Set Space)) :=
    (hcTwo.mono hSlab).of_le (by norm_num)
  have hvClosed : ContDiffOn ℝ 1 v' (Ic ×ˢ (univ : Set Space)) :=
    (hvTwo.mono hSlab).of_le (by norm_num)
  have hInterior : (Prod.fst ⁻¹' I : Set SpaceTime) ⊆ Ic ×ˢ univ :=
    fun z hz => ⟨Ioo_subset_Icc_self hz,mem_univ z.2⟩
  have hBoundsClosed := acoustic_sound_bounds_on_closedSlab hT
    hcClosed.continuousOn hvClosed.continuousOn hBounds
  have hSound (t : Ic) (x : Space) : c' (t,x) ≠ 0 := (hMin.trans_le (hLower t x)).ne'
  have hNext (n : ℕ) (hbn : b ≤ n) (hnm : n < m) (prev : PhysicalInverseSpatialReadout J Y n)
      (_ : prev.manuscriptSize b ≤ P^aBase*src b) :
      ∃ top : PhysicalInverseSpatialReadout J Y (n+1),
        top.manuscriptSize (n+1) ≤ inverseStepFactor P n ^ dStep*
          (src (n+1)+top.manuscriptSize n+manuscriptBackgroundSobolevNorm (n+1) B Γ E*src b) := by
    have hm : n+1 ≤ m := Nat.succ_le_of_lt hnm
    have hB' : ∀ t, HasSpatialWeakDerivativesTo (max (n+1+2) (b+4)) (fun l => B l t) :=
      fun t l e hl => hB t l e (hl.trans_le (max_le_max (Nat.add_le_add_right hm 2) le_rfl))
    have hΓ' : ∀ t, HasSpatialWeakDerivativesTo (max (n+1+1) (b+3)) (fun l => Γ l t) :=
      fun t l e hl => hΓ t l e (hl.trans_le (max_le_max (Nat.add_le_add_right hm 1) le_rfl))
    have hX' : HasTimeL2SpatialWeakDerivativesTo (n+1) X :=
      fun l e hl => hX l e (hl.trans_le hm)
    have hE' : ∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => E l t) :=
      fun t l e hl => hE t l e (hl.trans_le hm)
    have hBasePrev : prev.sobolevSize b ≤ P^a₀*src b := by
      rw [prev.sobolevSize_eq base hbn le_rfl (fun t x => (hMin.trans_le (hLower t x)).ne')]
      exact hBase
    obtain ⟨G₀,G₁,hMaterial,N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDb,hW,hWr,hQr,hAdd,hU,hUr,
        hInitial,hRate,hDisp,hKr,hNorm⟩ :=
      velocity hT hP hα hR hTs hTsi hbn Φ v' hVphys hSlab hLm hBackm hvTwo hODE
        hvS hvJets hvWords J hcTwo hCm hcPos hcS hcJets hctS hRange hMassPos
        B Γ E hB' hΓ' hBbase hΓRel hBLo hInit hKf hLv hTP hKfP hLvP hForward hBackward hGradVel hMassRange
        hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
        Y prev X hX' hX₀ hBasePrev hvtS hvtPath hDecay hE' hErep hPressure hMass hExt Gweight hWeighted hGw
        (fun t ht x => (hBounds t ht x).2.2) Benv b₀ hDt
        (fun t ht x => ⟨(hDx t ht x).1,(hDx t ht x).2.1,by
          change ‖gamma (t,x)‖ ≤ Benv ‖x‖
          rw [hΓEq ⟨t,Ioo_subset_Icc_self ht⟩ x]
          exact (hDx t ht x).2.2⟩) hB₀
    have hcSpatial := contDiffOn_one_spatialWords_of_tensor (m := n+2) isOpen_Ioo
      (fun t ht => hcS ⟨t,Ioo_subset_Icc_self ht⟩) (fun k _ => (hcJets k).mono hInterior)
    have hvSpatial := contDiffOn_one_spatialWords_of_tensor (m := n+2) isOpen_Ioo
      (fun t ht => hvS ⟨t,Ioo_subset_Icc_self ht⟩) (fun k _ => (hvJets k).mono hInterior)
    exact hStep hT hR hP hα hTs hTR hbn c v hc hv hCm hVm hMin hLower
      hC hV hKc hKv hLc hLvTime hLdc hLdv J Y base prev hfDrive hJDrive
      hcClosed hvClosed hcSpatial hvSpatial hγ hcS hvS hγS hRange hDensity hBoundsClosed hOdd
      Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment B Γ E U X hB' hΓ' hBbase hΓbase hBLo
      hU hUr hX' hX₀ hMass hPressure hBase rate disp hRate hDisp hKr hNorm
  obtain ⟨top,Z,hZ,hZ₀,hInitZ,hEstimate⟩ :=
    exists_manuscriptWeightedInverseOutput_of_same_solution_steps hT hP J Y hSound hbm aBase dStep
      X B Γ E base (PhysicalInverseSpatialReadout.manuscriptSize_base_bound hP a₀ base X hBase) hNext
  have hAngular : 1 ≤ Sobolev.angularFourierFactor := by
    unfold Sobolev.angularFourierFactor
    apply (Real.le_sqrt zero_le_one (by positivity)).mpr
    calc
      (1:ℝ)^2 ≤ (6:ℝ)^3 := by norm_num
      _ ≤ (2*Real.pi)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3
  have hSrcAngular (k : ℕ) : src k ≤ Sobolev.angularFourierFactor*src k :=
    le_mul_of_one_le_left (weightedInverseSourceSobolevNorm_nonneg X k) hAngular
  have hBg₀ (k : ℕ) : 0 ≤ manuscriptBackgroundSobolevNorm k B Γ E := by
    unfold manuscriptBackgroundSobolevNorm
    positivity
  have hRecursion : SameSolutionManuscriptRecursion J Y P d b m X B Γ E := by
    intro n hbn hnm prev
    obtain ⟨stepOutput,hStepBound⟩ := hNext n hbn hnm prev (by
      rw [prev.manuscriptSize_eq base hbn le_rfl hSound]
      exact PhysicalInverseSpatialReadout.manuscriptSize_base_bound hP a₀ base X hBase)
    have hPrev := stepOutput.manuscriptSize_eq prev (Nat.le_succ n) le_rfl hSound
    rw [hPrev] at hStepBound
    have hCost : 0 ≤ src (n+1)+prev.manuscriptSize n+
        manuscriptBackgroundSobolevNorm (n+1) B Γ E*src b := by
      have hPrevNorm : 0 ≤ prev.sobolevSize n :=
        weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement
      exact add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg X _)
        (mul_nonneg Sobolev.angularFourierFactor_pos.le hPrevNorm))
        (mul_nonneg (hBg₀ _) (weightedInverseSourceSobolevNorm_nonneg X _))
    have hExp : dStep ≤ d := by dsimp only [d]; omega
    have hPowers : inverseStepFactor P n ^ dStep ≤ inverseStepFactor P n ^ d :=
      pow_le_pow_right₀ ((one_le_two.trans hP).trans (le_inverseStepFactor hP n)) hExp
    refine ⟨stepOutput,?_⟩
    rw [← inverseStepFactor_pow]
    refine hStepBound.trans ((mul_le_mul_of_nonneg_right hPowers hCost).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hSrcAngular (n+1)) le_rfl)
        (mul_le_mul_of_nonneg_left (hSrcAngular b) (hBg₀ _)))
      (pow_nonneg (zero_le_one.trans ((one_le_two.trans hP).trans (le_inverseStepFactor hP n))) _)
  refine ⟨hRecursion,top,Z,hZ,hZ₀,hInitZ,hEstimate.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hSrcAngular m) (mul_le_mul_of_nonneg_left (hSrcAngular b) (hBg₀ m)))
    (mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) (Real.exp_nonneg _))

set_option maxRecDepth 7500 in
set_option maxHeartbeats 14000000 in
theorem exists_manuscriptWeightedInverseOutput_of_original_finite_drive
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ : ℕ) (hb : 5 ≤ b) :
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
      (base : PhysicalInverseSpatialReadout J Y b),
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
    let Bg (k : ℕ) := weightedInverseBackgroundSobolevNorm k B Γ E
    base.sobolevSize b ≤ P^a₀*src b →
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
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => E l t)) →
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
  obtain ⟨δ,d,hδ,_,hRun⟩ := exists_manuscriptWeightedInverseOutput_of_original_finite_drive_with_recursion basis ha hab hν hsub hQmax b a₀ hb
  refine ⟨δ,d,hδ,?_⟩
  intro T a R P hT hR hP hα hTime hTR m hbm c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLvTime hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y base hfDrive hJDrive τ I Ic ρ γ
    hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E X hB hΓ hBbase hΓbase hBLo hX hX₀ hMass hPressure src Bg hBase
    Φ hL Vphys hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE hvJets hvWords hcJets hctS hMassPos hInit
    Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange gamma weightDrift r
    κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw
  exact (hRun hT hR hP hα hTime hTR hbm c v hc hv hCm hVm hMin hLower
    hC hV hKc hKv hLc hLvTime hLdc hLdv J Y base hfDrive hJDrive hγ hcS hvS hγS hRange hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment B Γ E X hB hΓ hBbase hΓbase hBLo
    hX hX₀ hMass hPressure hBase Φ hL hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE
    hvJets hvWords hcJets hctS hMassPos hInit hKf hLv hKfP hLvP
    hForward hBackward hGradVel hMassRange hκ hk hCurvMax hβmax hCβ
    hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw).2

end ChaplyginBlowup.Acoustic
