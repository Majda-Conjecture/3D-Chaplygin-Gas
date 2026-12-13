import ChaplyginBlowup.WeightedFixedVelocityFromOriginalSources
import ChaplyginBlowup.ClosedSlabActualFlowGeometry
import ChaplyginBlowup.JacobiBackgroundClosedJets

/-! The fixed-order velocity estimate uses the actual closed particle
flow built from the original background, its physical inverse and
the two material sources of the same displacement. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz Seed

set_option maxRecDepth 6000 in
set_option maxHeartbeats 13000000 in
/-- Construct the closed particle-flow qualifications and return the
fixed-order velocity, physical material rate and displacement on the
selected original solution. -/
theorem OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_original_slab_doubleSources_contDiffTwo
    (b a : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ,
    ∀ {T P aᵥ R : ℝ} (hT : 0 < T), 2 ≤ P → |aᵥ| ≤ (3:ℝ)/2 → 1 ≤ R →
    1+T+T⁻¹ ≤ P^a → ∀ {n : ℕ}, n < b → let m := n+1
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) {V : Set SpaceTime}, IsOpen V →
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let Sclosed := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    Sclosed ⊆ V → Measurable X → Measurable Y → ContDiffOn ℝ 2 v V →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) Sclosed) →
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : I) x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) →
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
    let e := momentumResidual ρ v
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
  obtain ⟨d,hRecover⟩ :=
    OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_original_doubleSources_closedRates b a hb
  refine ⟨d,?_⟩
  intro T P aᵥ R hT hP hWeight hR hTime n hn m Φ v V hV I τ Sclosed X Y
    hSlab hXm hYm hv hODE hvx hvJets hvWords hvt
    βseed c β ρ G J hc hcm hcPos hcx hcJets hct hcRange hMass γ Bg Γ E hBg hΓ hBg₀ hΓ₀ H hLow
    hStart Kflow Lvel hKf hLv hKfP hLvP hForward hBack hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hE hE₀ Gweight G₀ G₁ hWeighted hMaterial rMass ell slices U₀ U₁ hU₀ hU₁ h₀rep h₁rep hInit
  have hTP : 1+T ≤ P^a :=
    (le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans hTime
  have sqrt_le_one_add {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ 1+t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith only [ht,sq_nonneg t]⟩
  have hTs : Real.sqrt T ≤ P^a := (sqrt_le_one_add hT.le).trans hTP
  have hTsi : (Real.sqrt T)⁻¹ ≤ P^a := by
    rw [← Real.sqrt_inv]
    exact (sqrt_le_one_add (inv_nonneg.mpr hT.le)).trans
      ((by linarith only [hT.le] : 1+T⁻¹ ≤ 1+T+T⁻¹).trans hTime)
  have hDet (t : I) (x : Space) : (Piola.jacobian (fun y => X (t,y)) x).det ≠ 0 := by
    intro hZero
    have hPos := hMass (t,x) ⟨t.property,mem_univ x⟩
    change 0 < ρ (flowLift X (t,x))*(Piola.jacobian (fun y => X (t,y)) x).det at hPos
    rw [hZero,mul_zero] at hPos
    exact (lt_irrefl 0) hPos
  obtain ⟨Ftime,path,hPath,hField,hPathRep,hPathEq,hFlow,hX,hY,hXs,hYs,hXjets,hYjets⟩ :=
    exists_closedSlabActualFlowGeometry hT Φ v ⟨Lvel,zero_le_one.trans hLv⟩
      ⟨Kflow,zero_le_one.trans hKf⟩ hStart hODE (hv.continuousOn.mono hSlab) hvx hvWords hGradVel hDet
      (fun t x => hBack (t,x) ⟨t.property,mem_univ x⟩)
  have hPositive (t : I) (x : Space) : 0 < c (t,x) :=
    hcPos (t,x) (hSlab ⟨t.property,mem_univ x⟩)
  obtain ⟨hρjets,hβjets⟩ :=
    rho_and_weightDrift_spatialJets_contDiffOn_one (a := aᵥ) (zero_lt_one.trans_le hR)
      hPositive hcx hvx hcJets hvJets
  have hResiduals (t : I) :
      ContDiff ℝ ∞ (fun x => γ (t,x)) ∧ ContDiff ℝ ∞ (fun x => e (t,x)) :=
    residuals_contDiff_spaceSlice_of_contDiffTwo hV
      (fun x => hSlab ⟨t.property,mem_univ x⟩) hc hv (hPositive t) (hcx t) (hvx t) (hct t) (hvt t)
  have hJacResidual (t : I) : ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x)) :=
    (hResiduals t).2.fderiv_right (by simp)
  exact hRecover hT hP hWeight hR hTs hTsi hn Φ v hV
    hSlab hX hXm hY hYm hv hFlow Ftime hPath hField hPathRep hPathEq hXs hYs hvx hXjets hYjets hvJets
    J hc hcm hcPos hcx hρjets hβjets hcRange hMass (fun t => (hResiduals t).1)
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow hStart hKf hLv hTP hKfP hLvP hForward hBack hGradVel hRange
    hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    hJacResidual hE hE₀ Gweight G₀ G₁ hWeighted hMaterial U₀ U₁ hU₀ hU₁ h₀rep h₁rep hInit

end ChaplyginBlowup.Acoustic
