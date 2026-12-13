import ChaplyginBlowup.JacobiFiniteWeightedKinematicTraceC1
import ChaplyginBlowup.PhysicalPiolaCoefficientsFromClosedFlow
import ChaplyginBlowup.ClosedSlabFlowSpatialFamilies
import ChaplyginBlowup.ClosedSlabMassPoincare
import ChaplyginBlowup.PhysicalFlowGradientFiniteTime

/-! Use the actual finite-order flow and Piola coefficients in the
velocity-trace estimate with the two physical sources. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz Seed EulerContinuousTimeIntegral

private theorem exists_closedSlab_spatialWord_norm_bound {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (U : Icc (0:ℝ) T → BoundedContinuousFunction Space E) (hU : Continuous U) :
    ∃ M : ℝ, ∀ (t : Icc (0:ℝ) T) (x : Space), ‖U t x‖ ≤ M := by
  let W : ContinuousMap (Icc (0:ℝ) T) (BoundedContinuousFunction Space E) := ⟨U,hU⟩
  refine ⟨‖W‖,?_⟩
  intro t x
  exact ((U t).norm_coe_le_norm x).trans (W.norm_coe_le_norm t)

set_option maxRecDepth 5300 in
set_option maxHeartbeats 15000000 in
theorem AcousticDriveSolution.finiteWeightedVelocity_from_slab_doubleSources_closedRates
    (b a aSource : ℕ) (hb : 5 ≤ b) :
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
    ∀ {fA : SpaceTime → ℝ} {JA : SpaceTime → Space} (Yac : AcousticDriveSolution T hT c v fA JA)
      (prev : PhysicalInverseSpatialReadout J Yac n) (src : List Space → TimeL2 T EnergySpace),
    let Fbase := weightedInverseSourceSobolevNorm src b
    let Ftop := weightedInverseSourceSobolevNorm src m+prev.sobolevSize n
    let rhs := Ftop+H m*Fbase
    let e := momentumResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => E l t)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let γa (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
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
    ‖spatialSobolevTraceSize U₁ b‖ ≤ P^aSource*Fbase → ‖spatialSobolevTraceSize U₁ m‖ ≤ Z aSource*rhs →
    labelTimeSobolevNorm U₀ b+Real.sqrt T*‖spatialSobolevTraceSize U₁ b‖ ≤ P^aSource*Fbase →
    labelTimeSobolevNorm U₀ m+Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖ ≤ Z aSource*rhs →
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
  obtain ⟨gX,haX,flowGeometry⟩ := completeFlow_closed_physicalSobolev_geometry_low_high a b (by omega : 1 ≤ b)
  obtain ⟨eRaw,piolaCoefficients⟩ := exists_physicalPiola_coefficients_of_closed_particle_flow a
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (Real.exp ((eRaw:ℝ)*θ (b+2))) (by norm_num : (1:ℝ)<2)
  let g := max (max (2*a+2) aSource) (max gX (eRaw*(b+3)+u+a+eRaw))
  have hRawg : eRaw*(b+3)+u+a+eRaw ≤ g := (le_max_right _ _).trans (le_max_right _ _)
  have hGeomg : 2*a+2 ≤ g := (le_max_left _ _).trans (le_max_left _ _)
  have hSourceg : aSource ≤ g := (le_max_right _ _).trans (le_max_left _ _)
  have hXg : gX ≤ g := (le_max_left _ _).trans (le_max_right _ _)
  have heg : eRaw ≤ g := (show eRaw ≤ eRaw*(b+3)+u+a+eRaw by omega).trans hRawg
  have hag := haX.trans hXg
  obtain ⟨eVel,velocity⟩ := OrdinaryJacobiSolution.exists_finite_physical_kinematic_trace_via_same_Dz_closedRates b g hb
  refine ⟨eVel,?_⟩
  intro T P aᵥ R hT hP haw hR ht hti n hbn m Φ v V hV I τ Sclosed X Y hSlabPhys
    hX hXmeas hY hYmeas hv hFlow Ftime path hPath hField hPathRep hPathEq hXs hvBack hvx hXjets hYjets hvjets
    A βseed c β ρ G J hc hcm hcpos hcx hρjets hβjets hcRan hw γ hγSlice Bg Γ E hBg hΓ hBgRep hΓRep H hHlow Z
    hStart Kflow Lvel hKf hLv hTP hKfP hLvP hForward hBackward hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin L
    fA JA Yac prev src Fbase Ftop rhs e hEs hE hErep γa Gweight G₀ G₁ hWeighted hMaterial rMass ell slices
    U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hU₁init hTrace₀ hTrace₁ hSources₀ hSources₁
  have hne (t : I) (x : Space) : c (t,x) ≠ 0 := (hcpos (t,x) (hSlabPhys ⟨t.property,mem_univ x⟩)).ne'
  have hEqΓ (t : I) (x : Space) : γ (t,x) = γa (t,x) :=
    relativeMassResidual_inv_sound ((hc.contDiffAt (hV.mem_nhds (hSlabPhys ⟨t.property,mem_univ x⟩))).differentiableAt
      (by norm_num)) (hne t x)
  have hΓAc (t : I) : (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γa (t,x) :=
    (hΓRep t).mono fun x h => h.trans (hEqΓ t x)
  let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hInc : interior ⊆ Sclosed := Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ)
  have hγx (t : I) : ContDiff ℝ ∞ (fun x => γa (t,x)) :=
    (funext (hEqΓ t)) ▸ hγSlice t
  let hBackground (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hBgSmooth (t : I) : ContDiff ℝ ∞ (hBackground t) :=
    energyPairMap.contDiff.comp (((hcx t).sub contDiff_const).prodMk (hvx t))
  have hBgWords (j : ℕ) (hj : j ≤ 3) : HasContinuousBoundedSpatialDerivativesTo j hBackground :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) Bg hBackground hBgSmooth hBg hBgRep
  have hCwords : HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => c (t,x)) := by
    have h := (hBgWords 3 le_rfl).map (WithLp.fstL 2 ℝ ℝ Space) hBgSmooth
    change HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => c (t,x)-1) at h
    simpa only [sub_add_cancel] using h.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hcx t).sub contDiff_const) (fun _ => contDiff_const)
  have hVwords (j : ℕ) (hj : j ≤ 3) : HasContinuousBoundedSpatialDerivativesTo j (fun (t : I) x => v (t,x)) :=
    (hBgWords j hj).map (WithLp.sndL 2 ℝ ℝ Space) hBgSmooth
  obtain ⟨Vw,hVcont,hVw⟩ := (hVwords 0 (by decide)) [] (by simp)
  obtain ⟨Mv',hMv'⟩ := exists_closedSlab_spatialWord_norm_bound Vw hVcont
  have hvb (l : List Space) (hl : l.length ≤ 1) :
      ∃ M : ℝ, ∀ z ∈ Sclosed, ‖orderedDerivative (spacetimeSpatialWord l) v z‖ ≤ M := by
    cases l with
    | nil =>
      exact ⟨Mv',fun z hz => by
        change ‖v z‖ ≤ Mv'
        have h := hMv' ⟨z.1,hz.1⟩ z.2
        rw [hVw] at h
        exact h⟩
    | cons q l =>
      have hnil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst l
      refine ⟨Lvel*‖q‖,fun z hz => ?_⟩
      have hd := (hv.contDiffAt (hV.mem_nhds (hSlabPhys hz))).differentiableAt (by norm_num)
      change ‖directional (0,q) v z‖ ≤ Lvel*‖q‖
      rw [← velocityJacobian_apply hd]
      exact ((velocityJacobian v z).le_opNorm q).trans
        (mul_le_mul_of_nonneg_right (hGradVel ⟨z.1,hz.1⟩ z.2) (norm_nonneg _))
  have hp₁ := one_le_two.trans hP
  have hp₀ := zero_lt_two.trans_le hP
  have hr : 0 ≤ r := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  let Cinv := Real.sqrt P*Kflow
  have hCinv : 0 < Cinv := mul_pos (Real.sqrt_pos.mpr hp₀) (zero_lt_one.trans_le hKf)
  have hCinvP : Cinv ≤ P^g := calc
    _ ≤ P*P^a := mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hp₁)) hKfP (zero_le_one.trans hKf) hp₀.le
    _ = P^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp₁ ((show a+1 ≤ 2*a+2 by omega).trans hGeomg)
  have hJmaxP : 1+r*Lvel ≤ P^g := calc
    _ ≤ P^(a+a)+P^(a+a) := add_le_add (one_le_pow₀ hp₁) ((mul_le_mul hrP hLvP (zero_le_one.trans hLv)
      (pow_nonneg hp₀.le _)).trans_eq (pow_add _ _ _).symm)
    _ = 2*P^(a+a) := (two_mul _).symm
    _ ≤ P*P^(a+a) := mul_le_mul_of_nonneg_right hP (pow_nonneg hp₀.le _)
    _ = P^((a+a)+1) := (pow_succ' P _).symm
    _ ≤ _ := pow_le_pow_right₀ hp₁ ((show a+a+1 ≤ 2*a+2 by omega).trans hGeomg)
  have hTπ : 1+T/Real.pi ≤ P^g := (add_le_add le_rfl (div_le_self hT.le (by linarith only [Real.pi_gt_three]))).trans
    (hTP.trans (pow_le_pow_right₀ hp₁ hag))
  have hIsUnit (t : ℝ) (ht' : t ∈ I) (x : Space) := hFlow.jacobian_isUnit ⟨t,ht'⟩ x
  have hJacInv (t : ℝ) (ht' : t ∈ I) (x : Space) :
      ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cinv := by
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hRange ⟨t,ht'⟩ x).2) (hBackward (t,x) ⟨ht',mem_univ _⟩)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hAb (z : SpaceTime) (hz : z.1 ∈ I) : ‖A z‖ ≤ Lvel :=
    hGradVel ⟨z.1,hz⟩ (X z)
  have hTimeInt : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := ae_timeInterior T
  have hSlabA : ∀ᵐ z ∂labelSlabMeasure T, ‖A z‖ ≤ Lvel :=
    (Measure.quasiMeasurePreserving_fst.ae hTimeInt).mono fun z hz => hAb z (Ioo_subset_Icc_self hz)
  have hA : MemLp A ∞ (labelSlabMeasure T) := memLp_top_of_bound
    (continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Ioo hTimeInt
      (hFlow.continuous_gradient.mono hInc)) Lvel hSlabA
  have hAmax := Measure.ae_ae_of_ae_prod hSlabA
  have hρ : ContDiffOn ℝ 2 ρ V := hc.inv (fun z hz => (hcpos z hz).ne')
  have hρp (z : SpaceTime) (hz : z ∈ Sclosed) : 0 < ρ z := inv_pos.mpr (hcpos z (hSlabPhys hz))
  have hβmeas : AEStronglyMeasurable β (slabVolume T) :=
    ((contDiffOn_one_of_spatialJet_zero (hβjets 0)).continuousOn.mono hInc).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hGwords (j : ℕ) (hj : j ≤ 1) : HasContinuousBoundedSpatialDerivativesTo j (fun (t : I) x => γ (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) Γ _ hγSlice hΓ hΓRep
  let Mv : ℝ≥0 := ⟨max Mv' 0,le_max_right _ _⟩
  have hMv (t : I) (x : Space) : ‖v (t,x)‖ ≤ Mv := by
    have h := hMv' t x
    rw [hVw] at h
    exact h.trans (le_max_left _ _)
  have hρd (t : I) (x : Space) : HasFDerivWithinAt ρ (fderiv ℝ ρ (t,x)) Sclosed (t,x) :=
    ((hρ.contDiffAt (hV.mem_nhds (hSlabPhys ⟨t.property,mem_univ x⟩))).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨mass⟩ := exists_massSpatialFamily_of_closedPaths hT.le hXs
    (fun t => (hvx t).differentiable (by simp)) hFlow.path_rate hFlow.jacobian_rate hρd
    (fun t x => hρp (t,x) ⟨t.property,mem_univ x⟩) (inv_pos.mpr hp₀)
    (fun t x => (hRange t x).1) hMv hγSlice (hGwords 1 le_rfl)
  let entries (t : I) (x : Space) := spatialOperatorEntries (velocityJacobian e (t,x))
  have hEntries (t : I) : ContDiff ℝ ∞ (entries t) := spatialOperatorEntries.contDiff.comp (hEs t)
  have hEwords : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => velocityJacobian e (t,x)) := by
    have ha : HasContinuousBoundedSpatialDerivativesTo 1 entries :=
      hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (m := 3) (by decide) E entries hEntries hE hErep
    have heq : (fun (t : I) x => spatialMatrixAction (entries t x)) = fun (t : I) x => velocityJacobian e (t,x) :=
      funext fun t => funext fun x => ContinuousLinearMap.ext (spatialMatrixAction_entries_apply _)
    exact (congrArg (fun F : I → Space → (Space →L[ℝ] Space) =>
      HasContinuousBoundedSpatialDerivativesTo 1 F) heq).mp (ha.map spatialMatrixAction hEntries)
  obtain ⟨hDs,hDwords⟩ := materialVelocityJacobian_firstWords_of_finiteTimeResidual hV hSlabPhys
    hc hv hcx hvx hEs hCwords (hVwords 2 (by decide)) hEwords
  have hGrad (t : I) (x : Space) : HasFDerivWithinAt (velocityJacobian v)
      (fderiv ℝ (velocityJacobian v) (t,x)) Sclosed (t,x) :=
    (((velocityJacobian_contDiffOn_one_of_two hV hv).contDiffAt
      (hV.mem_nhds (hSlabPhys ⟨t.property,mem_univ x⟩))).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨flow⟩ := exists_flowSpatialFamily_of_closedPaths hT.le hXs hvx hFlow.path_rate
    hFlow.jacobian_rate hGrad hFlow.jacobian_isUnit hMv (zero_le_one.trans hKf) (zero_le_one.trans hLv)
    (fun t x => hForward (t,x) ⟨t.property,mem_univ x⟩)
    (fun t x => hBackward (t,x) ⟨t.property,mem_univ x⟩) hGradVel hDs hDwords
  have hMassRate (t : I) (x : Space) : HasDerivWithinAt (fun s => lagrangianMass X ρ (s,x))
      (γ (flowLift X (t,x))*lagrangianMass X ρ (t,x)) I (t:ℝ) :=
    lagrangianMass_hasDerivWithinAt_of_flowRates t.property
      (fun s hs => (hXs ⟨s,hs⟩).differentiable (by simp) x) ((hvx t).differentiable (by simp) (X (t,x)))
      (hFlow.path_rate t x) (hFlow.jacobian_rate t x) (hρd t (X (t,x)))
      (hρp (t,X (t,x)) ⟨t.property,mem_univ _⟩).ne'
  have hJac := contDiffOn_one_of_spatialJet_zero (velocityJacobian_spatialJet_contDiffOn_one hXjets 0)
  have hwc : ContDiffOn ℝ 1 (lagrangianMass X ρ) Sclosed :=
    lagrangianMass_contDiffOn_one_of_jacobian hX hJac ((hρ.mono hSlabPhys).of_le (by norm_num))
      (fun t => (hXs t).differentiable (by simp))
  have hΓc : ContDiffOn ℝ 1 γ V :=
    relativeMassResidual_contDiffOn_one hV hv hρ (fun z hz => (inv_pos.mpr (hcpos z hz)).ne')
  have hAlong (x : Space) : ContinuousOn (fun t => γ (flowLift X (t,x))) I := by
    have hPx : ContinuousOn (fun t => X (t,x)) I :=
      hX.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_univ x⟩)
    exact hΓc.continuousOn.comp (continuous_id.continuousOn.prodMk hPx)
      (fun t ht => hSlabPhys ⟨ht,mem_univ _⟩)
  have hPoincare := J.physical_mass_Poincare_of_closedRates hT hStart
    (fun x => hρp (0,x) ⟨left_mem_Icc.mpr hT.le,mem_univ x⟩) hwc.continuousOn
    (inv_pos.mpr hp₀) (fun t ht x => (hRange ⟨t,ht⟩ x).1)
    (fun t ht x => hMassRate ⟨t,ht⟩ x) hAlong (hGwords 0 (by decide))
  obtain ⟨hPres,_⟩ := hFlow.massChangeOfVariables hT Φ (hv.continuousOn.mono hSlabPhys)
    hXmeas hcm.inv hρp hw (fun t => hXs t)
  have hSm : MeasurableSet interior := measurableSet_Ioo.prod MeasurableSet.univ
  have hMassMeas : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    (hwc.continuousOn.mono hInc).aemeasurable hSm
  have hMassPos : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => hw z (hInc hz)
  have hCurvMeas : AEStronglyMeasurable (jacobiCurvature ρ v) (slabVolume T) :=
    ((jacobiCurvature_continuousOn_of_two hV hρ hv (fun z hz => (inv_pos.mpr (hcpos z hz)).ne')).mono
      (hInc.trans hSlabPhys)).aestronglyMeasurable hSm
  obtain ⟨K,B,hK,hKquad,hB,hβA,hκBound⟩ :=
    physicalJacobi_label_coercivity_of_massChange hPres hMassMeas hMassPos hr hCurvMax hβmax hCurvMeas
      hβmeas hCurv hβraw hβJac hQuadratic hMargin
  have hDet (t : I) (x : Space) : 0 < (velocityJacobian X (t,x)).det := by
    change 0 < (fderiv ℝ (fun y => X (t,y)) x).det
    rw [spatial_fderiv_det_eq_piola ((hXs t).differentiable (by simp) x)]
    exact pos_of_mul_pos_right (hw (t,x) ⟨t.property,mem_univ x⟩)
      (hρp (t,X (t,x)) ⟨t.property,mem_univ _⟩).le
  have lowPow : P^a ≤ P^g := pow_le_pow_right₀ (one_le_two.trans hP) hag
  have hH (i : ℕ) : 0 ≤ H i := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have monoZ {i k : ℕ} (hik : i ≤ k) : Z i ≤ Z k := by
    have hθ : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
    exact mul_le_mul (pow_le_pow_right₀ (one_le_two.trans hP) (Nat.mul_le_mul_right _ hik))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hik) hθ))
      (Real.exp_pos _).le (pow_nonneg (zero_le_two.trans hP) _)
  let back (s : I) (x : Space) := (Φ s).symm x
  have hBackSmooth (t : I) : ContDiff ℝ ∞ (back t) := hvBack t
  have hPHb : H b ≤ P^a :=
    ((weightedInverseBackgroundSobolevNorm_monotone Bg Γ E (by omega : b ≤ b+2)).trans
      (le_mul_of_one_le_left (hH _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)))).trans hHlow
  have currentGeometry := flowGeometry hT hP hFlow Ftime hPath hField hPathRep hPathEq hDet hKf hLv hTP hKfP hLvP hForward hBackward
    back hBackSmooth (fun t => (Φ t).apply_symm_apply) (fun t => (Φ t).symm_apply_apply) hGradVel
    m (by dsimp only [m]; omega) Bg Γ E
    (fun t l u hl => hBg t l u (hl.trans_le (le_max_left _ _)))
    (fun t l u hl => hΓ t l u (hl.trans_le (le_max_left _ _))) hBgRep hΓAc hcx hγx hPHb
  obtain ⟨dX,JX,KX,LX,Nb,Nh,hdX,hJX,hKX,hLX,hNb,hNh,hJK,hKXP,hdetP,hNbP,hNhP,hGeo⟩ := currentGeometry
  let t₀ : I := ⟨0,left_mem_Icc.mpr hT.le⟩
  have hBack₀ (x : Space) : back t₀ x = x := (hStart (back t₀ x)).symm.trans ((Φ t₀).apply_symm_apply x)
  have hGeoX (t : I) : hasPhysicalCompositionBounds (Φ t) b dX JX KX LX Nb ∧
      hasPhysicalCompositionBounds (Φ t) m dX JX KX LX Nh := by
    have eq : (fun x => X (t,back t₀ x)) = (Φ t : Space → Space) := funext fun x => by rw [hBack₀]
    exact ⟨by simpa only [eq] using (hGeo t₀ t).1,by simpa only [eq] using (hGeo t₀ t).2.1⟩
  have hGeoY (t : I) : hasPhysicalCompositionBounds ((Φ t).symm) b dX JX KX LX Nb ∧
      hasPhysicalCompositionBounds ((Φ t).symm) m dX JX KX LX Nh := by
    have eq : (fun x => X (t₀,back t x)) = ((Φ t).symm : Space → Space) := funext fun x => hStart (back t x)
    exact ⟨by simpa only [eq] using (hGeo t t₀).1,by simpa only [eq] using (hGeo t t₀).2.1⟩
  have hGeom (F : ℝ → Space ≃ₜ Space)
      (hf : ∀ t : I, hasPhysicalCompositionBounds (F t) b dX JX KX LX Nb ∧
        hasPhysicalCompositionBounds (F t) m dX JX KX LX Nh) :
      0 < dX ∧ 1 ≤ JX ∧ 1 ≤ KX ∧ 0 ≤ LX ∧ 0 < Nb ∧ 0 < Nh ∧
      JX ≤ 6*KX^6 ∧ KX ≤ P^g ∧ Real.sqrt (dX⁻¹) ≤ P^g ∧ Nb ≤ P^g ∧ Nh ≤ Z g*H m ∧
      (∀ t : I, hasPhysicalCompositionBounds (F t) b dX JX KX LX Nb) ∧
      ∀ t : I, hasPhysicalCompositionBounds (F t) m dX JX KX LX Nh :=
    ⟨hdX,hJX,hKX,hLX,hNb,hNh,hJK,hKXP.trans (pow_le_pow_right₀ (one_le_two.trans hP) hXg),
      hdetP.trans (pow_le_pow_right₀ (one_le_two.trans hP) hXg),hNbP.trans (pow_le_pow_right₀ (one_le_two.trans hP) hXg),
      hNhP.trans (mul_le_mul_of_nonneg_right (monoZ hXg) (hH m)),fun t => (hf t).1,fun t => (hf t).2⟩
  let cap (k : ℕ) := P^(eRaw*(k+1))*Real.exp ((eRaw:ℝ)*θ k)*H k
  have hBase₄ : (3:ℝ)^5*H 4 ≤ P^a := (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (by omega : 5 ≤ b+3))
    (weightedInverseBackgroundSobolevNorm_monotone Bg Γ E (by omega : 4 ≤ b+2)) (hH 4) (by positivity)).trans hHlow
  have hRaw (k : ℕ) (hk : 4 ≤ k) (hBgK : k+2 ≤ max (m+2) (b+4))
      (hΓK : k+1 ≤ max (m+1) (b+3)) (t : I) :=
    piolaCoefficients hT hP hR haw hFlow Ftime hPath hField hPathRep hPathEq hStart hDet
    hKf hLv hTP hKfP hLvP hForward hBackward back hBackSmooth
    (fun t => (Φ t).apply_symm_apply) (fun t => (Φ t).symm_apply_apply) hGradVel k hk Bg Γ E
    (fun t l u hl => hBg t l u (hl.trans_le hBgK)) (fun t l u hl => hΓ t l u (hl.trans_le hΓK))
    hBgRep hΓAc hcx hvx hγx hcRan hBase₄ t
  have hCapPos (k : ℕ) : 0 < cap k := by dsimp only [cap,H,weightedInverseBackgroundSobolevNorm]; positivity
  have hHbase : H (b+2) ≤ P^a :=
    (le_mul_of_one_le_left (hH _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hHlow
  have hCap₀ : cap (b+2) ≤ P^g := calc
    _ ≤ P^(eRaw*(b+3))*P^u*P^a := mul_le_mul
      (mul_le_mul_of_nonneg_left (hu.le.trans (pow_le_pow_left₀ zero_le_two hP u)) (pow_nonneg (zero_le_two.trans hP) _))
      hHbase (hH _) (by positivity)
    _ = P^(eRaw*(b+3)+u+a) := by rw [pow_add,pow_add]
    _ ≤ _ := pow_le_pow_right₀ (one_le_two.trans hP)
      ((show eRaw*(b+3)+u+a ≤ eRaw*(b+3)+u+a+eRaw by omega).trans hRawg)
  have hCap₁ : cap m ≤ Z g*H m := mul_le_mul_of_nonneg_right (monoZ heg) (hH m)
  have hRaw₀ (t : I) := hRaw (b+2) (by omega)
    (by omega : b+2+2 ≤ max (m+2) (b+4)) (by omega : b+2+1 ≤ max (m+1) (b+3)) t
  have hRaw₁ (t : I) := hRaw m (by dsimp only [m]; omega) (le_max_left _ _) (le_max_left _ _) t
  have hRwords : BoundedOperatorSpatialWords 0 Sclosed (halfResidualVelocityJacobian v γ ∘ flowLift X) := by
    intro l hl
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    obtain ⟨Γw,hΓw,hΓrep⟩ := hGwords 0 (by decide) [] (by simp)
    obtain ⟨Cγ,hCγ⟩ := exists_closedSlab_spatialWord_norm_bound Γw hΓw
    refine ⟨Lvel+Cγ/2*‖(1 : Space →L[ℝ] Space)‖,?_⟩
    intro z hz
    have hg : |γ (flowLift X z)| ≤ Cγ := by
      have he' := hCγ ⟨z.1,hz.1⟩ (X z)
      rw [hΓrep,Real.norm_eq_abs] at he'
      exact he'
    change ‖halfResidualVelocityJacobian v γ (flowLift X z)‖ ≤ _
    unfold halfResidualVelocityJacobian
    refine (norm_sub_le _ _).trans (add_le_add (hAb z hz.1) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg (by norm_num)) (norm_nonneg _)
  have hFbase := weightedInverseSourceSobolevNorm_nonneg src b
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg src m)
    (weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement))
    (mul_nonneg (hH m) hFbase)
  have hBaseCost := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp₁ hSourceg) hFbase
  have hHighCost := mul_le_mul_of_nonneg_right (monoZ hSourceg) hRhs
  have hResult := velocity hT hP (haw.trans (by norm_num)) hR (ht.trans lowPow) (hti.trans lowPow)
    (Nat.lt_succ_of_le hbn) Φ v hX hXmeas hY hYmeas (hv.mono hSlabPhys) hFlow hXs hvBack hvx hXjets hYjets hvjets hvb J
    (hc.mono hSlabPhys) hcm (fun z hz => hcpos z (hSlabPhys hz)) hcx hρjets hβjets hcRan hw hγSlice hMassRate
    Bg Γ E hBg hΓ hBgRep hΓRep (hHlow.trans lowPow)
    (hGeom Φ hGeoX) (hGeom (fun t => (Φ t).symm) hGeoY) hRange (hCapPos (b+2)) (hCapPos m) hCap₀ hCap₁
    (fun t => ⟨⟨(hRaw₀ t).1,(hRaw₀ t).2.1⟩,(hRaw₀ t).2.2.1⟩)
    (fun t => ⟨⟨(hRaw₁ t).1,(hRaw₁ t).2.1⟩,(hRaw₁ t).2.2.1⟩) flow mass
    hr hκ hCinv hCβ (zero_le_one.trans hLv) hk hCinvP (hκP.trans lowPow) hJmaxP hTπ hIsUnit hJacInv
    K B hK hKquad hB hβA hPoincare hκBound hA hAmax hRwords
    (hCapPos (b+2)).le (hCapPos m).le hCap₀ hCap₁ (fun t => (hRaw₀ t).2.2.2) (fun t => (hRaw₁ t).2.2.2)
    Gweight G₀ G₁ hWeighted hMaterial U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep Yac prev src
    (hTrace₀.trans hBaseCost) (hTrace₁.trans hHighCost)
    (hSources₀.trans hBaseCost) (hSources₁.trans hHighCost)
  obtain ⟨N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDb,hW,hWr,hQr,hAdd,hU,hUr,hInitial,
    hRate,hDisp,hKinematic,hSize⟩ := hResult
  exact ⟨N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDb,hW,hWr,hQr,hAdd,hU,hUr,
    hInitial hU₁init,hRate,hDisp,hKinematic,hSize⟩

end ChaplyginBlowup.Acoustic
