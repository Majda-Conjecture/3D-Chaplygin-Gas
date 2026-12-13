import ChaplyginBlowup.JacobiDisplacementMaterialClosedRates
import ChaplyginBlowup.CorrectedFlowVelocityClosedRates
import ChaplyginBlowup.ClosedSlabFlowChangeOfVariables
import ChaplyginBlowup.CorrectedFlowTraceSourceBudget
import ChaplyginBlowup.PhysicalDoubleSourceReadout

/-! The two sources and the time-square-integrable velocity must belong to
the same given displacement. Its corrected material derivative is estimated
before the time trace is taken. The returned velocity represents that displacement. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz

set_option maxRecDepth 4500 in
set_option maxHeartbeats 14000000 in
theorem exists_displacement_velocityTrace_via_corrected_material_closedRates
    (b a₀ a₁ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → |a| ≤ 2 → 1 ≤ R →
    Real.sqrt T ≤ P^a₁ → (Real.sqrt T)⁻¹ ≤ P^a₁ → ∀ m : ℕ, b ≤ m →
    ∀ (e : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient a R y.2⟫
    ContDiffOn ℝ 1 X slab → Measurable X → ContDiffOn ℝ 1 Y slab → Measurable Y →
    ContDiffOn ℝ 2 v slab → ContDiffOn ℝ 2 c slab → Measurable c →
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ 1 (velocityJacobian X) slab →
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => Y (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    (∀ y ∈ slab, 0 < c y) → (∀ y ∈ slab, 0 < lagrangianMass X ρ y) →
    ∀ {C₀ : ℝ}, 0 < C₀ → (∀ t ∈ I, ∀ y, ‖Real.sqrt (lagrangianMass X ρ (t,y)) • inverseFlowJacobian X (t,y)‖ ≤ C₀) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ) (K B₀ : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    ActsAsSlabCoefficient B₀ (fun y => β (flowLift X y) • 1) →
    MemLp (velocityJacobian v) ∞ μ → MemLp (fun y => β y • (1:Space →L[ℝ] Space)) ∞ μ → MemLp γ ∞ μ →
    ∀ (g₀ g₁ gOrd : MassSlabL2 T ρ) {βseed : SpaceTime → ℝ} (sol : OrdinaryJacobiSolution X v ρ βseed gOrd),
    solvesJacobiLabel X v ρ β g₀ g₁ sol.displacement →
    ∀ (V₀ Vᵤ : List Space → spaceFirstL2 T) (S : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m V₀ → HasSpatialWeakDerivativesTo m Vᵤ →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V₀ []) t x = g₀ (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Vᵤ []) t x = sol.velocity (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (S []) t x = g₁ (t,x)) →
    ∀ (src : List Space → TimeL2 T EnergySpace) (Vprev : List Space → Trace T SpatialL2)
      (Wprev : List Space → Trace T EnergySpace) (rate disp : List Space → spaceFirstL2 T),
    let Xₘ := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
    let C (n : ℕ) := P^(n*(m+1))*Real.exp ((n:ℝ)*Xₘ)
    let L := weightedInverseSourceSobolevNorm src b
    let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
    let H := weightedInverseSourceSobolevNorm src m+weightedInversePhysicalSobolevNorm (m-1) r Vprev Wprev rate disp+B m*L
    labelTimeSobolevNorm V₀ b ≤ P^a₁*L → labelTimeSobolevNorm V₀ m ≤ C a₁*H →
    labelTimeSobolevNorm Vᵤ b ≤ P^a₁*L → labelTimeSobolevNorm Vᵤ m ≤ C a₁*H →
    ‖spatialSobolevTraceSize S b‖ ≤ P^a₁*L → ‖spatialSobolevTraceSize S m‖ ≤ C a₁*H →
    ∃ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2) (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ)
      (F : MassSlabL2 T ρ) (W V U₁ : List Space → Trace T SpatialL2),
      let z := sol.velocity-Q g₁
      (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N g t x = g (t,x)) ∧
      IsSliceSolenoidalProjection ρ Q ∧ IsWeakMassMaterialDerivative ρ v z F ∧
      HasSlabSobolevBounds b m (N F) (P^d*L) (C d*H) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) ∧
      traceToLp hT.le (W []) = N z ∧ traceToLp hT.le (V []) = N (Q g₁) ∧
      (∀ l, U₁ l = W l+V l) ∧ traceToLp hT.le (U₁ []) = N sol.velocity ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (U₁ []) t x = sol.velocity (t,x)) ∧
      (S [] (leftEndpoint hT.le) = 0 → U₁ [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize U₁ m‖ ≤ C d*H := by
  obtain ⟨s,p,hMaterial⟩ := exists_displacement_corrected_material_sobolev_closedRates b a₀ hb
  obtain ⟨D,q,hD,hTrace⟩ := exists_velocityTrace_after_materialFlow_closedRates b a₀ hb
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  let t₀ := b+2*a₁+2
  let c₀ := p+s+t₀+b+70
  let a' := 6*c₀+a₁+a₀+k+1
  let d := 15*(a'+q+13)
  refine ⟨d,?_⟩
  intro T P a R hT hP ha hR ht hti m hbm e v c I slab X Y ρ γ μ β
    hX hXm hY hYm hv hc hcm hFlow hJac hXs hYs hvs hcs hγs hvWords hMass hpos hw C₀ hc₀ hCi hRan
    U G E hU hG hU₀ hG₀ B hBase flow mass K B₀ hK hB hJ hβ hγ g₀ g₁ gOrd βseed sol hSol
    V₀ Vᵤ S hV₀ hVᵤ hS hId₀ hIdᵤ hId₁ src Vprev Wprev rate disp θ C L r H ha₀ ha₁ hu₀ hu₁ hs₀ hs₁
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_two.trans hP
  have hθ : 0 ≤ θ := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  let O := slabInterior T
  have hInt : (O : Set SpaceTime) ⊆ slab := fun _ hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hρ : ContDiffOn ℝ 2 ρ slab := hc.inv fun y hy => (hpos y hy).ne'
  have hρp (y : SpaceTime) (hy : y ∈ slab) : 0 < ρ y := inv_pos.mpr (hpos y hy)
  have hv₁ : ContDiffOn ℝ 1 v slab := hv.of_le (by norm_num)
  have hρ₁ : ContDiffOn ℝ 1 ρ slab := hρ.of_le (by norm_num)
  have hc₁ : ContDiffOn ℝ 1 c slab := hc.of_le (by norm_num)
  have hΓ := relativeMassResidual_contDiffOn_one O.isOpen (hv.mono hInt) (hρ.mono hInt)
    (fun y hy => (hρp y (hInt hy)).ne')
  obtain ⟨hPres,hSlicePres⟩ := hFlow.massChangeOfVariables hT e hv.continuousOn hXm hcm.inv hρp hw hXs
  have hW := lagrangianMass_contDiffOn_one_of_jacobian hX hJac hρ₁
    (fun t => (hXs t).differentiable (by simp))
  have hScale := (hW.sqrt (fun y hy => (hw y hy).ne')).inv
    (fun y hy => (Real.sqrt_pos.mpr (hw y hy)).ne')
  have hHalf : MemLp (fun y => γ y/2) ∞ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγ.const_mul ((2:ℝ)⁻¹)
  have hXPath (t : I) (x : Space) :
      HasDerivWithinAt (fun s => X (s,x)) (v (flowLift X (t,x))) I (t:ℝ) := hFlow.path_rate t x
  have hIsUnit (t : ℝ) (ht : t ∈ I) (x : Space) : IsUnit (velocityJacobian X (t,x)) :=
    hFlow.jacobian_isUnit ⟨t,ht⟩ x
  obtain ⟨_,_,_,Q,F,N,_,_,_,_,hSolQ,_,hN,hProj,_,hDz,_,hBound⟩ :=
    hMaterial hT hP ha hR m hbm v c hRan U G E hU hG hU₀ hG₀ hvs hcs hγs hBase
      X Y (hX.continuousOn.mono hInt) (fun t ht => hXs ⟨t,Ioo_subset_Icc_self ht⟩)
      (fun t ht => hYs ⟨t,Ioo_subset_Icc_self ht⟩) hYm (hv.mono hInt) (hρ.mono hInt)
      (fun y hy => hρp y (hInt hy)) hΓ.continuousOn (hW.continuousOn.mono hInt)
      hXPath hMass (fun y _ => Prod.ext rfl ((e y.1).symm_apply_apply y.2))
      (fun y _ => Prod.ext rfl ((e y.1).apply_symm_apply y.2))
      (fun t ht x => hw (t,x) ⟨ht,mem_univ _⟩) hIsUnit hc₀ hCi hPres
      flow mass K B₀ hK hB hJ hβ hHalf g₀ g₁ gOrd sol hSol
  have hL := weightedInverseSourceSobolevNorm_nonneg src b
  have hBₘ : 0 ≤ B m := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hBL : B m*L ≤ H := le_add_of_nonneg_left (add_nonneg (weightedInverseSourceSobolevNorm_nonneg src m)
    (weightedInversePhysicalSobolevNorm_nonneg hT.le (m-1) Vprev Wprev rate disp))
  have hH := (mul_nonneg hBₘ hL).trans hBL
  obtain ⟨hSrep,h₀,h₁,hᵤ⟩ := physicalDoubleSource_slabBounds_of_source_sizes hT hP hL hH hbm N hN
    g₀ g₁ sol.velocity V₀ Vᵤ S hV₀ hVᵤ hId₀ hIdᵤ hS hId₁ ht ha₀ ha₁ hu₀ hu₁ hs₀ hs₁
  obtain ⟨hz,hF⟩ := hBound t₀ src Vprev Wprev rate disp h₀ h₁ hᵤ
  obtain ⟨Z,J,W,V',U₁,hZ₀,hJ₀,hId,hW,hV',hU₁,hSum,hVrep,hUrep,hUae,hInit,
      hzl,hzh,hfl,hfh,hTr,_,hRec⟩ :=
    hTrace hT hP m hbm e v c hX.continuousOn hY.continuousOn hYm hρ₁.continuousOn hW.continuousOn
      (hY.mono hInt) (hc₁.mono hInt) (hScale.mono hInt) hcm (fun y hy => hpos y (hInt hy))
      (hv.continuousOn.mono hInt) (spatialDivergence_contDiffOn_one O.isOpen (hv.mono hInt)).continuousOn
      hΓ.continuousOn hγ hXPath hMass hw hPres (fun t => hSlicePres t) hRan hvWords hvs hcs
      U G E hU hG hU₀ hG₀ hγs hBase N Q hN sol.velocity g₁ F (hProj g₁) hDz hz hF S hS hSrep
  have hW₀ := hId [] (Nat.zero_le _)
  rw [hZ₀,LinearIsometryEquiv.symm_apply_apply] at hW₀
  have hBfix : B b ≤ P^a₀ := calc
    _ ≤ B (b+2) := weightedInverseBackgroundSobolevNorm_monotone U G E (by omega)
    _ ≤ (3:ℝ)^(b+2)*B (b+2) := le_mul_of_one_le_left (by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity)
      (one_le_pow₀ (by norm_num))
    _ ≤ _ := hBase
  have hlo {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP₁ h
  have hhi {i j : ℕ} (h : i ≤ j) : C i ≤ C j := mul_le_mul (hlo (Nat.mul_le_mul_right _ h))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hθ)) (Real.exp_pos _).le (by positivity)
  have h1 : a₁ ≤ a' := by dsimp only [a']; omega
  have h3 : 3*c₀ ≤ a' := by dsimp only [a']; omega
  have h4 : 4*c₀ ≤ a' := by dsimp only [a']; omega
  have h6 : 6*c₀ ≤ a' := by dsimp only [a']; omega
  have hk' : D ≤ P^a' := hk.le.trans ((pow_le_pow_left₀ zero_le_two hP _).trans (hlo (by dsimp only [a']; omega)))
  have hBd := correctedVelocity_trace_original_cost (a := a') hT hP hD.le hbm U G E Z J W S U₁ hL hH
    (hBfix.trans (hlo (by dsimp only [a']; omega))) hk' (ht.trans (hlo h1)) (hti.trans (hlo h1)) hBL
    (hzl.trans (mul_le_mul_of_nonneg_right (hlo h3) hL)) (hzh.trans (mul_le_mul_of_nonneg_right (hhi h4) hH))
    (hfh.trans (mul_le_mul_of_nonneg_right (hhi h6) hH)) (hs₀.trans (mul_le_mul_of_nonneg_right (hlo h1) hL))
    (hs₁.trans (mul_le_mul_of_nonneg_right (hhi h1) hH)) (hTr m hbm le_rfl) q (by simpa only [mul_assoc] using hRec)
  have h6d : 6*c₀ ≤ d := by dsimp only [d]; omega
  refine ⟨N,Q,F,W,V',U₁,hN,hSolQ,hDz,hF.mono ?_ (mul_le_mul_of_nonneg_right (hhi h6d) hH),
    hW,hU₁,hW₀,hVrep,hSum,hUrep,hUae,hInit,hBd⟩
  exact mul_le_mul_of_nonneg_right (hlo (show 5*c₀ ≤ d by omega)) hL

end ChaplyginBlowup.Acoustic
