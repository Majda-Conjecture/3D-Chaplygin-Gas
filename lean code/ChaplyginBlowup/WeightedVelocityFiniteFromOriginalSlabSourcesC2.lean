import ChaplyginBlowup.WeightedFiniteVelocityFromSlabSourcesC1
import ChaplyginBlowup.JacobiFiniteEstimatedMaterialSourcesC2
import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.ClosedSlabActualFlowGeometry
import ChaplyginBlowup.JacobiBackgroundClosedJets

/-! The actual finite double sources feed the same projected variational
solution and the trace of its corrected velocity. All Sobolev inputs use
the original finite orders. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz Seed

set_option maxRecDepth 5300 in
set_option maxHeartbeats 19000000 in
theorem AcousticDriveSolution.finiteWeightedVelocity_from_original_slab_sources_contDiffTwo
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a : ℕ) (hb : 5 ≤ b) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ d : ℕ,
    ∀ {T P aᵥ R : ℝ} (hT : 0 < T), 2 ≤ P → |aᵥ| ≤ (3:ℝ)/2 → 1 ≤ R →
    Real.sqrt T ≤ P^a → (Real.sqrt T)⁻¹ ≤ P^a → ∀ {n : ℕ}, b ≤ n → let m := n+1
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
    let A := velocityJacobian v ∘ flowLift X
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
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j Bg Γ E
    (3:ℝ)^(b+3)*H (b+2) ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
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
    let L (z : SpaceTime) := A z-(A z).adjoint+β (flowLift X z) • 1
    ∀ {fA f : SpaceTime → ℝ} {JA Fext : SpaceTime → Space} (Yac : AcousticDriveSolution T hT c v fA JA)
      (prev : PhysicalInverseSpatialReadout J Yac n) (src : List Space → TimeL2 T EnergySpace),
    HasTimeL2SpatialWeakDerivativesTo m src →
    let χ := conjugatingWeight aᵥ R
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
    let Fbase := weightedInverseSourceSobolevNorm src b
    let Ftop := weightedInverseSourceSobolevNorm src m+prev.sobolevSize n
    let rhs := Ftop+H m*Fbase
    prev.sobolevSize b ≤ P^a*Fbase →
    let e := momentumResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => directional (1,0) v (t,x)) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => E l t)) →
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
    ∃ (G₀ G₁ : MassSlabL2 T ρ),
      (∀ φ : 𝓓(slabInterior T,Space),
        (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪(Gweight-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) ∧
    ∃ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (Dz : MassSlabL2 T ρ)
      (W Vq U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      let z := J.velocity-Q G₁
      (∀ f, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) ∧
      IsSliceSolenoidalProjection ρ Q ∧ IsWeakMassMaterialDerivative ρ v z Dz ∧
      HasSlabSobolevBounds b m (N Dz) (P^d*Fbase) (Z d*rhs) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧ traceToLp hT.le (W []) = N z ∧
      traceToLp hT.le (Vq []) = N (Q G₁) ∧ (∀ l, U l = W l+Vq l) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x)) ∧
      U [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (rate []) t x =
        J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧ slices.symm (disp []) t x = J.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤ Z d*rhs := by
  obtain ⟨dFixed,dTop,sourceBounds⟩ :=
    AcousticDriveSolution.exists_finiteEstimatedJacobiMaterialSourcesC2 basis b a hb
  let dSource := max dFixed dTop
  obtain ⟨d,velocity⟩ := AcousticDriveSolution.finiteWeightedVelocity_from_slab_doubleSources_closedRates b a dSource hb
  refine ⟨d,?_⟩
  intro T P aᵥ R hT hP haw hR ht hti n hbn m Φ v V hV I τ Sclosed X Y hSlabPhys
    hXmeas hYmeas hv hODE hvx hvjets hvWords
    A βseed c β ρ G J hc hcm hcpos hcx hcjets hct hcRan hw γ Bg Γ E hBg hΓ hBgRep hΓRep H hHlow Z
    hStart Kflow Lvel hKf hLv hTP hKfP hLvP hForward hBackward hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin L
    fA f JA Fext Yac prev src hSrc χ hSrcRep Fbase Ftop rhs
    hBase e hvtS hvtPath hDecay hE hErep γa hPressure hBal hExt Gweight hWeighted hGw hSubsonic rad
    radMax htβ hxβ hCap rMass ell slices
  have hDet (t : I) (x : Space) :
      (Piola.jacobian (fun a => X (t,a)) x).det ≠ 0 := by
    intro hd
    have hp := hw (t,x) ⟨t.property,mem_univ x⟩
    change 0 < ρ (flowLift X (t,x))*(Piola.jacobian (fun a => X (t,a)) x).det at hp
    rw [hd,mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hv₀ : ContinuousOn v Sclosed := hv.continuousOn.mono hSlabPhys
  obtain ⟨Ftime,path,hPath,hField,hPathRep,hPathEq,hFlow,hX,hY,hXs,hvBack,hXjets,hYjets⟩ :=
    exists_closedSlabActualFlowGeometry hT Φ v ⟨Lvel,zero_le_one.trans hLv⟩
      ⟨Kflow,zero_le_one.trans hKf⟩ hStart hODE hv₀ hvx hvWords hGradVel hDet
      (fun t x => hBackward (t,x) ⟨t.property,mem_univ x⟩)
  have hρp (t : I) (x : Space) : 0 < c (t,x) :=
    hcpos (t,x) (hSlabPhys ⟨t.property,mem_univ x⟩)
  obtain ⟨hρjets,hβjets⟩ :=
    rho_and_weightDrift_spatialJets_contDiffOn_one (a := aᵥ) (zero_lt_one.trans_le hR)
      hρp hcx hvx hcjets hvjets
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
  obtain ⟨G₀,G₁,U₀,U₁,hMaterial,hU₀,hU₁,h₀rep,h₁rep,hInit,hTrL,hTrH,hSL,hSH⟩ :=
    sourceBounds (f := f) (F := Fext) hT hP hR haw ht hti hbn hV hSlabPhys Yac hc hv hcx hvx hγAcS hEs hvtS (hvWords 1) hvtPath hcRan hDecay
      Bg Γ E hBg hΓ hE hBgRep hΓAc hErep hHlow J prev src hSrc hSrcRep hBase hPressure hExt
      Gweight hGw hBal Lc hTimeC hBdd
  have hFbase : 0 ≤ Fbase := weightedInverseSourceSobolevNorm_nonneg src b
  have hOff : 0 ≤ H m := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have hPrev : 0 ≤ prev.sobolevSize n :=
    weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg src m) hPrev)
    (mul_nonneg hOff hFbase)
  have hLo : P^dFixed ≤ P^dSource := pow_le_pow_right₀ (one_le_two.trans hP) (le_max_left _ _)
  have hHigh : Z dTop ≤ Z dSource := by
    have hd : dTop ≤ dSource := le_max_right _ _
    have hθ : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
    exact mul_le_mul
      (pow_le_pow_right₀ (one_le_two.trans hP) (Nat.mul_le_mul_right _ hd))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hθ))
      (Real.exp_pos _).le (by positivity)
  have hBudget (k : ℕ) : P^(k*(n+2))*Real.exp ((k:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3))) = Z k := by
    dsimp only [Z,m]
    push_cast
    ring_nf
  have hTopBudget : P^(dTop*(n+2))*Real.exp ((dTop:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))*rhs ≤
      Z dSource*rhs := by
    rw [hBudget]
    exact mul_le_mul_of_nonneg_right hHigh hRhs
  have hLowBudget := mul_le_mul_of_nonneg_right hLo hFbase
  obtain ⟨N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDb,hW,hWr,hQr,hAdd,hU,hUr,hInitial,hRate,hDisp,hKr,hNorm⟩ :=
    velocity hT hP haw hR ht hti hbn Φ v hV hSlabPhys hX hXmeas hY hYmeas hv hFlow
      Ftime hPath hField hPathRep hPathEq hXs hvBack hvx hXjets hYjets hvjets J
      hc hcm hcpos hcx hρjets hβjets hcRan hw hγSlice Bg Γ E hBg hΓ hBgRep hΓRep hHlow
      hStart hKf hLv hTP hKfP hLvP hForward hBackward hGradVel hRange
      hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin Yac prev src
      (fun t => (hEs t).fderiv_right (m := ∞) (by simp))
      (fun t l e hl => hE t l e (lt_of_lt_of_le hl (by omega))) hErep Gweight G₀ G₁ hWeighted hMaterial
      U₀ U₁ hU₀ hU₁ h₀rep h₁rep hInit
      (hTrL.trans hLowBudget) (hTrH.trans hTopBudget) (hSL.trans hLowBudget) (hSH.trans hTopBudget)
  exact ⟨G₀,G₁,hMaterial,N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDb,hW,hWr,hQr,hAdd,hU,hUr,
    hInitial,hRate,hDisp,hKr,hNorm⟩

end ChaplyginBlowup.Acoustic
