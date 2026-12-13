import ChaplyginBlowup.FixedVelocityFromPhysicalFlowCoefficients
import ChaplyginBlowup.ClosedFixedFlowGeometry
import ChaplyginBlowup.ClosedFixedPiolaCoefficients

/-! Fixed-order recovery on the original closed particle paths. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz Seed EulerContinuousTimeIntegral

set_option maxRecDepth 6000 in
set_option maxHeartbeats 47000000 in
theorem OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_original_doubleSources_closedRates
    (b a : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ,
    ∀ {T P aᵥ R : ℝ} (hT : 0 < T), 2 ≤ P → |aᵥ| ≤ (3:ℝ)/2 → 1 ≤ R →
    Real.sqrt T ≤ P^a → (Real.sqrt T)⁻¹ ≤ P^a → ∀ {n : ℕ}, n < b → let m := n+1
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) {V : Set SpaceTime}, IsOpen V →
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let Sclosed := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    Sclosed ⊆ V →
    ContDiffOn ℝ 1 X Sclosed → Measurable X → ContDiffOn ℝ 1 Y Sclosed → Measurable Y → ContDiffOn ℝ 2 v V →
    ClosedSlabFlowRegularity T X v →
    ∀ (Ftime : SmoothTimeField I Space Space) {path : Space → Trace T Space},
    ContDiff ℝ ∞ path →
    (∀ (t : I) x, Ftime.field t x = v (t,x)) →
    (∀ x (t : I), path x t = X (t,x)) →
    (∀ x, path x = (ContinuousLinearMap.const ℝ I) x+integral T hT.le (Ftime.superposition (path x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => Y (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => Y (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) Sclosed) →
    let A := velocityJacobian v ∘ flowLift X
    ∀ {βseed c : SpaceTime → ℝ},
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient aᵥ R y.2⟫
    let ρ (y : SpaceTime) := (c y)⁻¹
    ∀ {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ βseed G),
    ContDiffOn ℝ 2 c V → Measurable c → (∀ y ∈ V, 0 < c y) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => β (z.1,x)) z.2) Sclosed) →
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) → (∀ z ∈ Sclosed, 0 < lagrangianMass X ρ z) →
    let γ := relativeMassResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j Bg Γ E
    (3:ℝ)^(b+3)*H (b+2) ≤ P^a →
    (∀ x, X (0,x) = x) →
    ∀ {Kflow Lvel : ℝ}, 1 ≤ Kflow → 1 ≤ Lvel → 1+T ≤ P^a → Kflow ≤ P^a → Lvel ≤ P^a →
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
    let e := momentumResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    ∀ (Gweight G₀ G₁ : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β Gweight 0 J.displacement →
    (∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+
        spatialDivergence v y • φ y⟫ ∂slabVolume T)+
      (∫ y, ⟪(Gweight-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) →
    let rMass := ∫ t, lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ∂τ
    let ell := Real.pi/T*Real.exp (-rMass/2)
    let slices := slabSpatialSlices T
    ∀ (U₀ : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    U₁ [] (leftEndpoint hT.le) = 0 →
    ∃ (U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x)) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (rate []) t x =
        J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧ slices.symm (disp []) t x = J.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤
        P^d*(labelTimeSobolevNorm U₀ m+‖spatialSobolevTraceSize U₁ m‖) := by
  obtain ⟨eFlow,geometry⟩ := exists_fixedFlowGeometry_of_closed_particle_flow b a
  obtain ⟨ePiola,piola⟩ := exists_fixedPiolaCoefficients_of_closed_particle_flow b a (by omega)
  obtain ⟨d,recover⟩ := OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_physical_coefficients
    b a eFlow ePiola hb
  refine ⟨d,?_⟩
  intro T P aᵥ R hT hP haw hR ht hti n hnb m Φ v V hV I τ Sclosed X Y hSlabPhys
    hX hXmeas hY hYmeas hv hFlow Ftime path hPath hField hPathRep hPathEq hXs hvBack hvx hXjets hYjets hvjets
    A βseed c β ρ G J hc hcm hcpos hcx hρjets hβjets hcRan hw γ hγSlice Bg Γ E hBg' hΓ hBgRep hΓRep H hHlow
    hStart Kflow Lvel hKf hLv hTP hKfP hLvP hForward hBackward hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hEs hE hErep Gweight G₀ G₁ hWeighted hMaterial rMass ell slices U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hU₁init
  have hHb : H (b+2) ≤ P^a :=
    (le_mul_of_one_le_left (show 0 ≤ H (b+2) from by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hHlow
  have hDet (t : I) (x : Space) : 0 < (velocityJacobian X (t,x)).det := by
    change 0 < (fderiv ℝ (fun y => X (t,y)) x).det
    rw [spatial_fderiv_det_eq_piola ((hXs t).differentiable (by simp) x)]
    exact pos_of_mul_pos_right (hw (t,x) ⟨t.property,mem_univ x⟩)
      (inv_pos.mpr (hcpos (t,X (t,x)) (hSlabPhys ⟨t.property,mem_univ _⟩))).le
  have closedComposition := geometry hT hP Φ v hFlow Ftime hPath hField hPathRep hPathEq hStart hDet
    hKf hLv hTP hKfP hLvP hForward hBackward hvBack hGradVel Bg Γ E hBg' hΓ hBgRep hΓRep hcx hγSlice hHb
  let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have inc : interior ⊆ Sclosed := Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ)
  have hρS (t : I) : ContDiff ℝ ∞ (fun x => ρ (t,x)) :=
    (hcx t).inv fun x => (hcpos (t,x) (hSlabPhys ⟨t.property,mem_univ x⟩)).ne'
  obtain ⟨hwS,_⟩ := lagrangianMass_spatialSliceJets_of_C1 hXs hρS
    (fun j => (hXjets j).mono inc) (fun j => (hρjets j).mono inc)
  have closedPiola := piola hT hP hR haw hFlow Ftime hPath hField hPathRep hPathEq hStart hDet
    hKf hLv hTP hKfP hLvP hForward hBackward (fun (t : I) x => (Φ t).symm x) hvBack
    (fun t => (Φ t).apply_symm_apply) (fun t => (Φ t).symm_apply_apply) hGradVel
    Bg Γ E hBg' hΓ hBgRep hΓRep hcx hvx hγSlice hcRan hXs hwS hRange hHlow
  exact recover hT hP haw hR ht hti hnb Φ v hV hSlabPhys hX hXmeas hY hYmeas hv hFlow
    hXs hvx hXjets hYjets hvjets J hc hcm hcpos hcx hρjets hβjets hcRan hw hγSlice
    Bg Γ E hBg' hΓ hBgRep hΓRep hHlow hStart hKf hLv hTP hKfP hLvP hForward hBackward hGradVel hRange
    hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin hEs hE hErep
    Gweight G₀ G₁ hWeighted hMaterial U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hU₁init closedComposition closedPiola

end ChaplyginBlowup.Acoustic
