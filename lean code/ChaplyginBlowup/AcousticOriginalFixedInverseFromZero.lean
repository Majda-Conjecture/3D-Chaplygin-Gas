import ChaplyginBlowup.AcousticFixedOrderStepOnOriginalDrive
import ChaplyginBlowup.AcousticClosedSoundBounds
import ChaplyginBlowup.AcousticSpatialWordsFromTensor
import ChaplyginBlowup.WeightedFixedVelocityFromActualSlabSources
import ChaplyginBlowup.WeightedInverseFixedOrderAssembly
import ChaplyginBlowup.AcousticOriginalResidualIdentity

/-! Fixed-order induction for the original weighted solution.
Each step uses the original pressure equation and recovers the velocity
before constructing the same solution's higher acoustic trace. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
/-- Derive the fixed Sobolev bound from the original zero-order readout and
the actual velocity and acoustic constructions at each order through b. -/
theorem exists_fixedWeightedInverseReadout_of_original_zero_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dZero : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (dFixed : ℕ), 0 < δ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    1+T+T⁻¹ ≤ P^a₀ → T ≤ R →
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
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (s,x)-1,v' (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    HasTimeL2SpatialWeakDerivativesTo b X →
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
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    MemLp (fun z : SpaceTime => conjugatingWeight a R z.2 • F z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T (Function.uncurry ρ)),
    solvesJacobiLabel L v' (Function.uncurry ρ) weightDrift Gweight 0 J.displacement →
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T (Function.uncurry ρ)] (fun z =>
      conjugatingWeight a R z.2 • F z+weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) →
    ∃ base : PhysicalInverseSpatialReadout J Y b, base.sobolevSize b ≤ P^dFixed*src b := by
  obtain ⟨dVelocity,hVelocity⟩ :=
    AcousticDriveSolution.exists_fixedWeightedVelocity_from_actual_original_sources_contDiffTwo basis b a₀ hb hν
  obtain ⟨δ,dAcoustic,hδ,hAcoustic⟩ :=
    PhysicalInverseSpatialReadout.exists_original_fixed_step_of_recovered_fields basis ha hab hν hsub hQmax b a₀
  let dStep := dVelocity+dAcoustic+2
  refine ⟨δ,dZero+(dStep+1)*b,hδ,?_⟩
  intro T a R P hT hR hP hα hTime hTR c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLvTime hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y zero hfDrive hJDrive τ I Ic ρ γ
    hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E X hB hΓ hBbase hΓbase hBLo hX hX₀ hMass hPressure src hZero
    Φ hL Vphys hVphys hSlab hLm hBackm hvTwo hcTwo hcPos hODE hvJets hvWords hcJets hctS hMassPos hInit
    Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange gamma weightDrift r
    κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hvtS hvtPath hDecay hE hErep hExt Gweight hWeighted hGw
  subst L
  have hTs : Real.sqrt T ≤ P^a₀ := by
    have hT₁ : Real.sqrt T ≤ 1+T := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith [hT.le],by nlinarith only [hT.le,sq_nonneg T]⟩
    exact hT₁.trans ((le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans hTime)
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
  refine PhysicalInverseSpatialReadout.exists_fixed_readout_of_same_solution_steps
    hP b dZero dStep X zero hSound hZero ?_
  intro n hn prev
  have hXnext : HasTimeL2SpatialWeakDerivativesTo (n+1) X :=
    fun l e hl => hX l e (hl.trans_le (Nat.succ_le_of_lt hn))
  obtain ⟨U,rate,disp,hU,hUrep,hRate,hDisp,hKinem,hVel⟩ :=
    hVelocity hT hP hα hR hTime hn Φ v' hVphys hSlab hLm hBackm hvTwo hODE
      hvS hvJets hvWords J hcTwo hCm hcPos hcS hcJets hctS hRange hMassPos
      B Γ E hB hΓ hBbase hΓRel hBLo hInit hKf hLv hKfP hLvP hForward hBackward hGradVel hMassRange
      hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
      Y prev X hXnext hX₀ hvtS hvtPath hDecay hE hErep hPressure hMass hExt Gweight hWeighted hGw
      (fun t ht x => (hBounds t ht x).2.2) Benv b₀ hDt
      (fun t ht x => ⟨(hDx t ht x).1,(hDx t ht x).2.1,by
        change ‖gamma (t,x)‖ ≤ Benv ‖x‖
        rw [hΓEq ⟨t,Ioo_subset_Icc_self ht⟩ x]
        exact (hDx t ht x).2.2⟩) hB₀
  have hcSpatial := contDiffOn_one_spatialWords_of_tensor (m := n+2) isOpen_Ioo
    (fun t ht => hcS ⟨t,Ioo_subset_Icc_self ht⟩) (fun k _ => (hcJets k).mono hInterior)
  have hvSpatial := contDiffOn_one_spatialWords_of_tensor (m := n+2) isOpen_Ioo
    (fun t ht => hvS ⟨t,Ioo_subset_Icc_self ht⟩) (fun k _ => (hvJets k).mono hInterior)
  obtain ⟨_,_,_,_,_,_,_,top,hVelEq,hRateEq,hDispEq,hAc⟩ :=
    hAcoustic hT hR hP hα hTs hTR hn c v hc hv hCm hVm hMin hLower hC hV hKc hKv hLc hLvTime hLdc hLdv
      J Y prev hfDrive hJDrive hcClosed hvClosed hcSpatial hvSpatial hγ hcS hvS hγS
      hRange hDensity hBoundsClosed hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
      B Γ E U X hB hΓ hBbase hΓbase hBLo hU hUrep hXnext hX₀ hMass hPressure rate disp hRate hDisp hKinem
  refine ⟨top,PhysicalInverseSpatialReadout.sobolevSize_fixed_step_of_component_bounds
    (dVelocity := dVelocity) (dAcoustic := dAcoustic) hP prev top hSound X ?_ ?_⟩
  · simpa only [hVelEq,hRateEq,hDispEq] using hVel
  · let ell := Real.pi/T*Real.exp (-(∫ t, lpNorm (fun x => gamma (t,x)) ∞
        (volume : Measure Space) ∂τ)/2)
    have hAdd : ‖spatialSobolevTraceSize U (n+1)‖ ≤ ‖spatialSobolevTraceSize U (n+1)‖+
        labelTimeSobolevNorm rate (n+1)+ell*labelTimeSobolevNorm disp (n+1) :=
      (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg rate (n+1))).trans
        (le_add_of_nonneg_right (mul_nonneg (by dsimp only [ell]; positivity)
          (labelTimeSobolevNorm_nonneg disp (n+1))))
    rw [hVelEq,hRateEq,hDispEq]
    exact hAc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hAdd)
      (pow_nonneg (zero_le_two.trans hP) _))

end ChaplyginBlowup.Acoustic
