import ChaplyginBlowup.AcousticFixedOriginalDoubleSources
import ChaplyginBlowup.WeightedFixedVelocityFromClosedSlab
import ChaplyginBlowup.AcousticBesselSlabCoefficientData

/-! Fixed-order recovery on the original acoustic and Jacobi solution,
with the two physical sources and their derivative budgets produced in
the same proof. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz Seed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
/-- Recover the fixed-order velocity and displacement after forming the
actual double sources of the selected original solution. -/
theorem AcousticDriveSolution.exists_fixedWeightedVelocity_from_actual_original_sources_contDiffTwo
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a : ℕ) (hb : 5 ≤ b) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ d : ℕ,
    ∀ {T P aᵥ R : ℝ} (hT : 0 < T), 2 ≤ P → |aᵥ| ≤ (3:ℝ)/2 → 1 ≤ R →
    1+T+T⁻¹ ≤ P^a → ∀ {n : ℕ}, n < b → let m := n+1
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) {V : Set SpaceTime}, IsOpen V →
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let Sclosed := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    Sclosed ⊆ V →
    Measurable X → Measurable Y → ContDiffOn ℝ 2 v V →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) Sclosed) →
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : I) x => v (t,x))) →
    ∀ {βseed c : SpaceTime → ℝ},
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient aᵥ R y.2⟫
    let ρ (y : SpaceTime) := (c y)⁻¹
    ∀ {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ βseed G),
    ContDiffOn ℝ 2 c V → Measurable c → (∀ y ∈ V, 0 < c y) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => c (z.1,x)) z.2) Sclosed) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => directional (1,0) c (t,x))) →
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) → (∀ z ∈ Sclosed, 0 < lagrangianMass X ρ z) →
    let γ := relativeMassResidual ρ v
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j Bg Γ E
    (3:ℝ)^(b+3)*H (b+2) ≤ P^a →
    (∀ x, X (0,x) = x) →
    ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → Kflow ≤ P^a → Lvel ≤ P^a →
    (∀ z ∈ Sclosed, ‖velocityJacobian X z‖ ≤ Kflow) →
    (∀ z ∈ Sclosed, ‖inverseFlowJacobian X z‖ ≤ Kflow) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ Lvel) →
    let w (t : I) (x : Space) := lagrangianMass X ρ (t,x)
    (∀ t x, w t x ∈ Icc P⁻¹ P) →
    let r := T/Real.pi*Real.exp ((∫ t, lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ∂τ)/2)
    ∀ {κ k curvMax βmax Cβ : ℝ}, 0 < κ → 0 ≤ k → 0 ≤ curvMax → 0 ≤ βmax → 0 ≤ Cβ →
    κ⁻¹ ≤ P^a → r ≤ P^a →
    (∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ curvMax) →
    (∀ᵐ y ∂slabVolume T, |β y| ≤ βmax) →
    (∀ᵐ y ∂slabVolume T, ‖β y • velocityJacobian v y‖ ≤ Cβ) →
    (∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k*‖q‖^2) →
    κ ≤ 1-k*r^2-βmax*r-Cβ*r^2 →
    ∀ {fA f : SpaceTime → ℝ} {JA Fext : SpaceTime → Space} (Yac : AcousticDriveSolution T hT c v fA JA)
      (prev : PhysicalInverseSpatialReadout J Yac n) (src : List Space → TimeL2 T EnergySpace),
    HasTimeL2SpatialWeakDerivativesTo m src →
    let χ := conjugatingWeight aᵥ R
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
    let e := momentumResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => directional (1,0) v (t,x)) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let γa (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    IsMassSource τ (fun t x => ρ (t,x)) (fun z => weightedPressureBase aᵥ R v J.velocity Fext γa z+
      weightedPressureOperator aᵥ R c v z (Yac.state.p z,Yac.state.q z)) Yac.source →
    WeakBalanceOn (Ioo 0 T) Yac.state.p (fun z => vectorFlux (c z) (v z) (Yac.state.q z) (Yac.state.p z))
      (fun z => weightedScalarBase aᵥ R c f J.velocity z+weightedScalarOperator aᵥ R c γa v z (Yac.state.p z,Yac.state.q z)) →
    MemLp (fun z : SpaceTime => χ z.2 • Fext z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β Gweight 0 J.displacement →
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] (fun z =>
      χ z.2 • Fext z+weightedPressureOperator aᵥ R c v z (Yac.state.p z,Yac.state.q z)) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ ν*c (t,x)) →
    ∀ (rad : ℝ → ℝ) (radMax : ℝ),
    (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ rad ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ rad ‖x‖) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ rad ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ rad ‖x‖ ∧ ‖γ (t,x)‖ ≤ rad ‖x‖) →
    (∀ r ≥ 0, rad r ≤ radMax) →
    let rMass := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂τ
    let ell := Real.pi/T*Real.exp (-rMass/2)
    let slices := slabSpatialSlices T
    ∃ (U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x)) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (rate []) t x =
        J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧ slices.symm (disp []) t x = J.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤
        P^d*(weightedInverseSourceSobolevNorm src m+prev.sobolevSize n) := by
  obtain ⟨dSource,hSources⟩ :=
    PhysicalInverseSpatialReadout.exists_fixedDoubleSources_from_original_slab_contDiffTwo basis b a hb
  obtain ⟨dVelocity,hVelocity⟩ :=
    OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_original_slab_doubleSources_contDiffTwo b a hb
  refine ⟨dVelocity+dSource,?_⟩
  intro T P aᵥ R hT hP haw hR hTime n hn m Φ v V hV I τ Sclosed X Y hSlabPhys
    hXmeas hYmeas hv hODE hvx hvjets hvWords
    βseed c β ρ G J hc hcm hcpos hcx hcjets hct hcRan hw γ Bg Γ E hBg hΓ hBgRep hΓRep H hHlow
    hStart Kflow Lvel hKf hLv hKfP hLvP hForward hBackward hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    fA f JA Fext Yac prev src hSrc χ hSrcRep e hvtS hvtPath hDecay hE hErep γa hPressure hBal hExt
    Gweight hWeighted hGw hSubsonic rad radMax htβ hxβ hCap rMass ell slices
  have hTs : Real.sqrt T ≤ P^a := by
    have hT₁ : Real.sqrt T ≤ 1+T := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith [hT.le],by nlinarith only [hT.le,sq_nonneg T]⟩
    exact hT₁.trans ((le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans hTime)
  have hρp (t : I) (x : Space) : 0 < c (t,x) :=
    hcpos (t,x) (hSlabPhys ⟨t.property,mem_univ x⟩)
  have hResiduals (t : I) :
      ContDiff ℝ ∞ (fun x => γ (t,x)) ∧ ContDiff ℝ ∞ (fun x => e (t,x)) :=
    residuals_contDiff_spaceSlice_of_contDiffTwo hV
      (fun x => hSlabPhys ⟨t.property,mem_univ x⟩) hc hv (hρp t) (hcx t) (hvx t) (hct t) (hvtS t)
  have hγSlice (t : I) : ContDiff ℝ ∞ (fun x => γ (t,x)) := (hResiduals t).1
  have hEs (t : I) : ContDiff ℝ ∞ (fun x => e (t,x)) := (hResiduals t).2
  have hΓEq (t : I) (x : Space) : γ (t,x) = γa (t,x) :=
    relativeMassResidual_inv_sound
      ((hc.contDiffAt (hV.mem_nhds (hSlabPhys ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num))
      (hcpos (t,x) (hSlabPhys ⟨t.property,mem_univ x⟩)).ne'
  have hΓAc (t : I) : (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γa (t,x) :=
    (hΓRep t).mono fun x hx => hx.trans (hΓEq t x)
  have hγAcS (t : I) : ContDiff ℝ ∞ (fun x => γa (t,x)) :=
    (funext (hΓEq t)) ▸ hγSlice t
  obtain ⟨Lc,hTimeC,hBdd⟩ := bessel_source_lowBounds_of_radial_envelope_contDiffOne
    (γ := γa) hT hV hSlabPhys
    (hc.of_le (by norm_num)) hν rad
    (fun t ht' x => ⟨(hcRan ⟨t,Ioo_subset_Icc_self ht'⟩ x).2,hSubsonic t ht' x⟩)
    (fun t ht' x => (htβ t ht' x).1)
    (fun t ht' x => ⟨(hxβ t ht' x).1,by
      simpa only [← hΓEq ⟨t,Ioo_subset_Icc_self ht'⟩ x,Real.norm_eq_abs] using (hxβ t ht' x).2.2⟩)
    hCap
  obtain ⟨G₀,G₁,U₀,U₁,hMaterial,hU₀,hU₁,h₀rep,h₁rep,hInit,hSrcBound⟩ :=
    hSources (f := f) (F := Fext) hT hP hR haw hTs hn hV hSlabPhys Yac
      hc hv hcx hvx hγAcS hEs hvtS (hvWords 1) hvtPath hcRan hDecay
      Bg Γ E hBg hΓ hE hBgRep hΓAc hErep hHlow J prev src hSrc hSrcRep hPressure hExt
      Gweight hGw hBal Lc hTimeC hBdd
  obtain ⟨U,rate,disp,hU,hUrep,hRate,hDisp,hDrep,hBound⟩ :=
    hVelocity hT hP haw hR hTime hn Φ v hV hSlabPhys hXmeas hYmeas hv hODE hvx hvjets hvWords hvtS J
      hc hcm hcpos hcx hcjets hct hcRan hw Bg Γ E hBg hΓ hBgRep hΓRep hHlow
      hStart hKf hLv hKfP hLvP hForward hBackward hGradVel hRange
      hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
      (fun t l e hl => hE t l e (by omega)) hErep Gweight G₀ G₁ hWeighted hMaterial
      U₀ U₁ hU₀ hU₁ h₀rep h₁rep hInit
  refine ⟨U,rate,disp,hU,hUrep,hRate,hDisp,hDrep,hBound.trans ?_⟩
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hSrcBound (pow_nonneg (zero_le_two.trans hP) _)

end ChaplyginBlowup.Acoustic
