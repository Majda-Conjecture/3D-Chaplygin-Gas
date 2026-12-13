import ChaplyginBlowup.AcousticFiniteOrderStepOnOriginalDrive
import ChaplyginBlowup.ManuscriptInverseNorm

/-! Apply the checked original-drive acoustic step and translate its returned
same-solution readout to the manuscript's exact unit-scale normalization.
The actual velocity/base inputs and the existing time qualifications remain. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 5000000 in
/-- Apply the original-drive construction to the same J,Y, then convert its
returned norm. The recovered velocity and fixed-base estimates remain inputs. -/
theorem PhysicalInverseSpatialReadout.exists_original_inverse_step_in_manuscript_norm_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dVel : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (dStep : ℕ), 0 < δ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → T ≤ R → ∀ {n : ℕ}, b ≤ n →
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
      (base : PhysicalInverseSpatialReadout J Y b) (prev : PhysicalInverseSpatialReadout J Y n),
    MemLp f' 2 (labelSlabMeasure T) → MemLp Jsource 2 (labelSlabMeasure T) →
    let τ := timeMeasure T
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let m := n+1
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    ContDiffOn ℝ 1 c' (Ic ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v' (Ic ×ˢ (univ : Set Space)) →
    (∀ k : List Space, k.length ≤ n+2 →
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) c') (Prod.fst ⁻¹' I)) →
    (∀ k : List Space, k.length ≤ n+2 →
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) v') (Prod.fst ⁻¹' I)) →
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => c' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => v' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ (s : Ic) x, c' (s,x) ∈ Icc P⁻¹ P) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ Ic, ∀ x, alo ≤ c' (t,x) ∧ c' (t,x) ≤ ahi ∧ ‖v' (t,x)‖ ≤ ν*c' (t,x)) →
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
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (s,x)-1,v' (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = J.velocity (t,x)) →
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
    let rhs := src m+prev.sobolevSize n+Bg m*src b
    ∀ (rate disp : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m rate →
    HasSpatialWeakDerivativesTo m disp →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (rate []) t x = J.kinematics.Dξ (t,x)-
        relativeMassResidual (fun z => (c' z)⁻¹) v' (t,x) • J.kinematics.ξ (t,x) ∧
      (slabSpatialSlices T).symm (disp []) t x = J.kinematics.ξ (t,x)) →
    let rMass := ∫ t, lpNorm (fun x => relativeMassResidual (fun z => (c' z)⁻¹) v' (t,x)) ∞
      (volume : Measure Space) ∂τ
    let velocityCost := ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+
      (Real.pi/T*Real.exp (-rMass/2))*labelTimeSobolevNorm disp m
    velocityCost ≤ P^(dVel*(m+1))*Real.exp ((dVel:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*rhs →
    ∃ top : PhysicalInverseSpatialReadout J Y m,
      top.manuscriptSize m ≤ inverseStepFactor P n ^ dStep*
        (src m+top.manuscriptSize n+manuscriptBackgroundSobolevNorm m B Γ E*src b) := by
  obtain ⟨δ,d,hδ,hStep⟩ := PhysicalInverseSpatialReadout.exists_original_inverse_step_of_recovered_fields_finite_background
    basis ha hab hν hsub hQmax b a₀ dVel hb
  refine ⟨δ,d+5,hδ,?_⟩
  intro T a R P hT hR hP hα hTs hTR n hbn c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y base prev hfDrive hJDrive τ I Ic m ρ γ
    hcClosed hvClosed hcWords hvWords hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E U X hB hΓ hBbase hΓbase hBLo hU hU₀ hX hX₀ hMass hPressure src Bg hBase rhs rate disp hRate hDisp hKinem rMass velocityCost hVel
  obtain ⟨_,_,_,_,_,_,_,top,hTop⟩ := hStep hT hR hP hα hTs hTR hbn
    c v hc hv hCm hVm hMin hLower hC hV hKc hKv hLc hLv hLdc hLdv
    J Y base prev hfDrive hJDrive hcClosed hvClosed hcWords hvWords hγ hcS hvS hγS hRange hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment B Γ E U X
    hB hΓ hBbase hΓbase hBLo hU hU₀ hX hX₀ hMass hPressure hBase rate disp hRate hDisp hKinem hVel
  exact ⟨top,top.manuscriptSize_recursion hP n b d X B Γ E hTop⟩

end ChaplyginBlowup.Acoustic
