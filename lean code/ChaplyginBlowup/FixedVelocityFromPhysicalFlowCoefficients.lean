import ChaplyginBlowup.WeightedFiniteVelocityFromSlabSourcesC1
import ChaplyginBlowup.JacobiFixedVelocityFromActualSources
import ChaplyginBlowup.FixedCorrectedVelocityCoefficients
import ChaplyginBlowup.FixedTransportCoefficientBounds
import ChaplyginBlowup.ClosedSlabFiniteFlowGeometry
import ChaplyginBlowup.PhysicalPiolaCoefficientsFromClosedFlow
import ChaplyginBlowup.FixedVelocityBudget

/-! Recover the fixed-order velocity from the physical two-source equation.
The composition and Piola coefficient bounds can come from either the
closed particle paths or the local particle equation on the same slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz Seed EulerContinuousTimeIntegral

/-- Common fixed-order composition bounds for the actual flow and its inverse. -/
def HasFixedParticleCompositionBounds (b e : ℕ) (T P : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
    let I := Icc (0:ℝ) T
    let Y (t : ℝ) := (Φ t).symm
    ∃ d J N : ℝ, 0 < d ∧ 1 ≤ J ∧ 0 < N ∧ J ≤ P^e ∧ N ≤ P^e ∧
      ∀ F ∈ ({Φ,Y} : Set (ℝ → Space ≃ₜ Space)), ∀ t : I,
        ContDiff ℝ ∞ (F t : Space → Space) ∧
        (∀ x, d ≤ (fderiv ℝ (F t : Space → Space) x).det) ∧
        (volume : Measure Space).map (F t) ≤ ENNReal.ofReal J • volume ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (F t : Space → Space) x-1)) (b+2) N ∧
        ∀ j, 1 ≤ j → j ≤ b → ∀ x, ‖iteratedFDeriv ℝ j (F t : Space → Space) x‖ ≤ (P^e)^j

/-- The fixed-order source, mass-scaled, and readout matrices of this particle flow. -/
def HasFixedParticlePiolaBounds (b e : ℕ) (T P a R : ℝ)
    (X v : SpaceTime → Space) (ρ : SpaceTime → ℝ) : Prop :=
    let I := Icc (0:ℝ) T
    let D (z : SpaceTime) := velocitySkew v (flowLift X z)+conjugatingTransport a R v (flowLift X z) • 1
    let M := massScaledFlowJacobian X ρ
    let Read (z : SpaceTime) := (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z
    ∃ Nsrc Nmat Nread : ℝ, 0 < Nsrc ∧ 0 < Nmat ∧ 0 ≤ Nread ∧ Nsrc ≤ P^e ∧ Nmat ≤ P^e ∧ Nread ≤ P^e ∧
      ∀ t : I,
        (CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) Nsrc ∧
          CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian v (flowLift X (t,x)))) (b+2) Nsrc) ∧
        (CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) (b+2) Nmat ∧
          CoordinateL2Bound (fun x => spatialOperatorEntries (D (t,x))) (b+2) Nmat) ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (Read (t,x)-1)) (b+2) Nread

private theorem fixedVelocity_closedSpatialWord_norm_bound {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (f : Icc (0:ℝ) T → BoundedContinuousFunction Space E) (hf : Continuous f) :
    ∃ M : ℝ, ∀ t x, ‖f t x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
  exact ⟨M,fun t x => ((f t).norm_coe_le_norm x).trans (hM (mem_range_self t))⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 47000000 in
theorem OrdinaryJacobiSolution.exists_fixedWeightedVelocity_from_physical_coefficients
    (b a eFlow ePiola : ℕ) (hb : 5 ≤ b) :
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
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => Y (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) Sclosed) →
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
    HasFixedParticleCompositionBounds b eFlow T P Φ → HasFixedParticlePiolaBounds b ePiola T P aᵥ R X v ρ →
    ∃ (U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x)) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (rate []) t x =
        J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧ slices.symm (disp []) t x = J.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤
        P^d*(labelTimeSobolevNorm U₀ m+‖spatialSobolevTraceSize U₁ m‖) := by
  obtain ⟨Cmat,hCmat,hFixedMatrix⟩ := exists_fixed_correctedVelocityCoefficients b (by omega)
  obtain ⟨Cvel,hCvel,hFixedVwords⟩ := exists_fixed_velocity_transport_word_caps
  obtain ⟨Cγ,hCγ,hGammaCap⟩ := exists_halfResidual_slab_sup_bound
  let C₀ := max Cmat (max Cvel Cγ)
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1:ℝ)<2)
  let g := max (max eFlow ePiola) (max (a+u) (2*a+2))
  have hFlowg : eFlow ≤ g := (le_max_left _ _).trans (le_max_left _ _)
  have hPiolag : ePiola ≤ g := (le_max_right _ _).trans (le_max_left _ _)
  have hBg : a+u ≤ g := (le_max_left _ _).trans (le_max_right _ _)
  have hg₂ : 2*a+2 ≤ g := (le_max_right _ _).trans (le_max_right _ _)
  have hag : a ≤ g := (Nat.le_add_right a u).trans hBg
  obtain ⟨d₀,C,K₀,Kr,Cρ,hC,hK₀,hKr,hCρ,hRecovery⟩ :=
    OrdinaryJacobiSolution.exists_fixedVelocity_from_actualDoubleSourceC1 b g (by omega)
  obtain ⟨eKin,hKinematicBudget⟩ := exists_fixedVelocity_kinematic_cost b g d₀ C K₀ Kr hC hK₀ hKr
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (Cρ*Real.exp (8*((b:ℝ)+3)^3)) (by norm_num : (1:ℝ)<2)
  let aTrace := max (max (eKin+b+a) (q+4*(b+3)+a)) g
  have hGtoTrace : g ≤ aTrace := le_max_right _ _
  have hKtoTrace : eKin+b+a ≤ aTrace := (le_max_left _ _).trans (le_max_left _ _)
  have hBtoTrace : q+4*(b+3)+a ≤ aTrace := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨d,hTraceBudget⟩ := exists_fixedVelocity_trace_cost b aTrace
  refine ⟨d,?_⟩
  intro T P aᵥ R hT hP haw hR ht hti n hnb m Φ v V hV I τ Sclosed X Y hSlabPhys
    hX hXmeas hY hYmeas hv hFlow hXs hvx hXjets hYjets hvjets
    βseed c β ρ G J hc hcm hcpos hcx hρjets hβjets hcRan hw γ hγSlice Bg Γ E hBg' hΓ hBgRep hΓRep H hHlow
    hStart Kflow Lvel hKf hLv hTP hKfP hLvP hForward hBackward hGradVel w hRange
    r κ k curvMax βmax Cβ hκ hk hCurvMax hβmax hCβ hκP hrP hCurv hβraw hβJac hQuadratic hMargin
    e hEs hE hErep Gweight G₀ G₁ hWeighted hMaterial rMass ell slices U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hU₁init geometryCoeffs piolaCoeffs
  let A := velocityJacobian v ∘ flowLift X
  have hmb : m ≤ b := by dsimp only [m]; omega
  have hm : 1 ≤ m := by dsimp only [m]; omega
  let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hInc : interior ⊆ Sclosed := Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ)
  let hBackground (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hBgSmooth (t : I) : ContDiff ℝ ∞ (hBackground t) :=
    energyPairMap.contDiff.comp (((hcx t).sub contDiff_const).prodMk (hvx t))
  have hBgWords (j : ℕ) (hj : j ≤ 3) : HasContinuousBoundedSpatialDerivativesTo j hBackground :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) Bg hBackground hBgSmooth hBg' hBgRep
  have hCwords : HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => c (t,x)) := by
    have h := (hBgWords 3 le_rfl).map (WithLp.fstL 2 ℝ ℝ Space) hBgSmooth
    change HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => c (t,x)-1) at h
    simpa only [sub_add_cancel] using h.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hcx t).sub contDiff_const) (fun _ => contDiff_const)
  have hVwords (j : ℕ) (hj : j ≤ 3) : HasContinuousBoundedSpatialDerivativesTo j (fun (t : I) x => v (t,x)) :=
    (hBgWords j hj).map (WithLp.sndL 2 ℝ ℝ Space) hBgSmooth
  obtain ⟨Vw,hVcont,hVw⟩ := (hVwords 0 (by decide)) [] (by simp)
  obtain ⟨Mv',hMv'⟩ := fixedVelocity_closedSpatialWord_norm_bound Vw hVcont
  have hp₁ := one_le_two.trans hP
  have hp₀ := zero_lt_two.trans_le hP
  have hr : 0 ≤ r := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  let Cinv := Real.sqrt P*Kflow
  have hCinv : 0 < Cinv := mul_pos (Real.sqrt_pos.mpr hp₀) (zero_lt_one.trans_le hKf)
  have hCinvP : Cinv ≤ P^g := calc
    _ ≤ P*P^a := mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hp₁)) hKfP (zero_le_one.trans hKf) hp₀.le
    _ = P^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp₁ ((show a+1 ≤ 2*a+2 by omega).trans hg₂)
  have hJmaxP : 1+r*Lvel ≤ P^g := calc
    _ ≤ P^(a+a)+P^(a+a) := add_le_add (one_le_pow₀ hp₁) ((mul_le_mul hrP hLvP (zero_le_one.trans hLv)
      (pow_nonneg hp₀.le _)).trans_eq (pow_add _ _ _).symm)
    _ = 2*P^(a+a) := (two_mul _).symm
    _ ≤ P*P^(a+a) := mul_le_mul_of_nonneg_right hP (pow_nonneg hp₀.le _)
    _ = P^((a+a)+1) := (pow_succ' P _).symm
    _ ≤ _ := pow_le_pow_right₀ hp₁ ((show a+a+1 ≤ 2*a+2 by omega).trans hg₂)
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
  obtain ⟨hPres,hChange⟩ := hFlow.massChangeOfVariables hT Φ (hv.continuousOn.mono hSlabPhys)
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
  have hPP {i j : ℕ} (hij : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hp₁ hij
  have hLowPos (i : ℕ) : 0 ≤ H i := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  let N := (3:ℝ)^(b+3)*H (b+2)
  have hN : 0 < N := by dsimp only [N,H,weightedInverseBackgroundSobolevNorm]; positivity
  obtain ⟨dX,JX,NX,hdX,hJX,_,hJXP,_,hGeom⟩ := geometryCoeffs
  have geometry (F : ℝ → Space ≃ₜ Space) (hf : F ∈ ({Φ,fun t => (Φ t).symm} : Set (ℝ → Space ≃ₜ Space))) :
      ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (F t : Space → Space) ∧
      (∀ x, dX ≤ (fderiv ℝ (F t : Space → Space) x).det) ∧
      (volume : Measure Space).map (F t) ≤ ENNReal.ofReal JX • volume ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (F t : Space → Space) x‖ ≤ (P^eFlow)^i := by
    intro t ht
    obtain ⟨hS,hD,hMap,_,hcap⟩ := hGeom F hf ⟨t,Ioo_subset_Icc_self ht⟩
    exact ⟨hS,hD,hMap,fun i hi hj => hcap i hi (hj.trans hmb)⟩
  have hGeomX := geometry Φ (by simp)
  have hGeomY := geometry (fun t => (Φ t).symm) (by simp)
  obtain ⟨Nsrc,Nmat,Nread,hNsrc,hNmat,hNread,hNsrcP,hNmatP,hNreadP,hPiola⟩ := piolaCoeffs
  have hρRange (y : SpaceTime) (hy : y ∈ Sclosed) : P⁻¹ ≤ ρ y ∧ ρ y ≤ P := by
    obtain ⟨hlo,hhi⟩ := hcRan ⟨y.1,hy.1⟩ y.2
    have hcp := (inv_pos.mpr hp₀).trans_le hlo
    exact ⟨(inv_le_inv₀ hp₀ hcp).mpr hhi,
      by simpa only [inv_inv] using (inv_le_inv₀ hcp (inv_pos.mpr hp₀)).mpr hlo⟩
  have hwInt (y : SpaceTime) (hy : y ∈ (slabInterior T : Set SpaceTime)) : 0 < lagrangianMass X ρ y :=
    hw y (hInc hy)
  have hMInv := ((hwc.mono hInc).sqrt (fun y hy => (hwInt y hy).ne')).inv
    (fun y hy => (Real.sqrt_pos.2 (hwInt y hy)).ne')
  have hAvel := (velocityJacobian_contDiffOn_one_of_two hV hv).continuousOn.mono (hInc.trans hSlabPhys)
  have hβC := (contDiffOn_one_of_spatialJet_zero (hβjets 0)).continuousOn.mono hInc
  have hAbs := withDensity_absolutelyContinuous (slabVolume T) (ENNReal.ofReal ∘ ρ)
  have hInner : ∀ᵐ y ∂slabVolume T, y ∈ (slabInterior T : Set SpaceTime) := ae_restrict_mem hSm
  have hVel : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ) :=
    memLp_top_of_bound ((hAvel.aestronglyMeasurable hSm).mono_ac hAbs) Lvel
      (hAbs.ae_le (hInner.mono fun y hy => hGradVel ⟨y.1,Ioo_subset_Icc_self hy.1⟩ y.2))
  have hβMem : MemLp (fun y => β y • (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ) := by
    apply memLp_top_of_bound (((hβC.smul (continuousOn_const :
      ContinuousOn (fun _ : SpaceTime => (1 : Space →L[ℝ] Space)) (slabInterior T))).aestronglyMeasurable hSm).mono_ac hAbs)
      (βmax*‖(1 : Space →L[ℝ] Space)‖)
    apply hAbs.ae_le
    filter_upwards [hβraw] with y hy
    change ‖β y • (1 : Space →L[ℝ] Space)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  let Bγ := Cγ*‖spatialSobolevTraceSize Γ (b+3)‖
  have hBγ : 0 ≤ Bγ := by dsimp only [Bγ]; positivity
  have hΓcap : ∀ᵐ y ∂slabMassMeasure T ρ, ‖γ y/2‖ ≤ Bγ := by
    simpa only [Real.norm_eq_abs] using hGammaCap (ρ := ρ) Γ (b+3) (by omega) hγSlice hΓ hΓRep
  have hHalfΓ : MemLp (fun y => γ y/2) ∞ (slabMassMeasure T ρ) :=
    memLp_top_of_bound (((hΓc.continuousOn.mono (hInc.trans hSlabPhys)).div_const 2).aestronglyMeasurable hSm
      |>.mono_ac hAbs) Bγ hΓcap
  have hGamma : MemLp γ ∞ (slabMassMeasure T ρ) := by
    have he : (2:ℝ) • (fun y => γ y/2) = γ := by
      funext y
      change (2:ℝ)*(γ y/2) = γ y
      ring
    rw [← he]
    exact hHalfΓ.const_smul (2:ℝ)
  have hVint := hv.mono (hInc.trans hSlabPhys)
  have hDiv := spatialDivergence_contDiffOn_one (slabInterior T).isOpen hVint
  let M := massScaledFlowJacobian X ρ
  have hMc : ContinuousOn M (slabInterior T) := hMInv.continuousOn.smul (hJac.continuousOn.mono hInc)
  have hMm : MemLp M ∞ (labelSlabMeasure T) := by
    have hPt (y : SpaceTime) (hy : y ∈ (slabInterior T : Set SpaceTime)) : ‖M y‖ ≤ Cinv := by
      let t : I := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
      change ‖(Real.sqrt (w t y.2))⁻¹ • velocityJacobian X y‖ ≤ Cinv
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hi : (Real.sqrt (w t y.2))⁻¹ ≤ Real.sqrt P := calc
        _ ≤ (Real.sqrt (P⁻¹))⁻¹ :=
          (inv_le_inv₀ (Real.sqrt_pos.2 (hwInt y hy)) (Real.sqrt_pos.2 (inv_pos.mpr hp₀))).mpr
            (Real.sqrt_le_sqrt (hRange t y.2).1)
        _ = _ := by rw [Real.sqrt_inv,inv_inv]
      exact mul_le_mul hi (hForward y (hInc hy)) (norm_nonneg _) (Real.sqrt_nonneg _)
    have hVol : MemLp M ∞ (slabVolume T) :=
      memLp_top_of_bound (hMc.aestronglyMeasurable hSm) Cinv (hInner.mono hPt)
    change MemLp M ∞ ((timeMeasure T).prod (volume : Measure Space))
    rw [← slabVolume_eq_prod]
    exact hVol
  have hCurvIdentity : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, let y := flowLift X (t,x)
      jacobiCurvature ρ v y = γ y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y) := by
    filter_upwards [ae_timeInterior T] with t ht
    exact Eventually.of_forall fun x => jacobiCurvature_eq_materialDerivative_of_two
      (slabInterior T).isOpen (hρ.mono (hInc.trans hSlabPhys)) hVint
      (fun y hy => (hρp y (hInc hy)).ne') (show flowLift X (t,x) ∈ (slabInterior T : Set SpaceTime) from ⟨ht,mem_univ _⟩)
  have hInvLeft (y : SpaceTime) (_ : y ∈ (slabInterior T : Set SpaceTime)) : flowLift Y (flowLift X y) = y :=
    Prod.ext rfl ((Φ y.1).symm_apply_apply y.2)
  have hInvRight (y : SpaceTime) (_ : y ∈ (slabInterior T : Set SpaceTime)) : flowLift X (flowLift Y y) = y :=
    Prod.ext rfl ((Φ y.1).apply_symm_apply y.2)
  obtain ⟨lift,hLift⟩ := exists_normalisedSlabL2Equiv hPres hYmeas hInvLeft hMassMeas hMassPos
  obtain ⟨Mmass,hMmass⟩ := exists_timeOperator_action mass.normalise mass.normalise_continuous
  obtain ⟨Mγ,hMγ⟩ := exists_timeOperator_action mass.halfResidual mass.halfResidual_continuous
  obtain ⟨hDouble,_⟩ := solvesJacobiLabel_of_acoustic_materialAdjoint_closedRates hT
    (hX.continuousOn.mono hInc) (hY.mono hInc) hVint.continuousOn hDiv.continuousOn
    ((hρ.mono (hInc.trans hSlabPhys)).of_le (by norm_num)) (hΓc.continuousOn.mono (hInc.trans hSlabPhys))
    (hwc.continuousOn.mono hInc) hMInv hFlow.path_rate hMassRate hInvLeft hInvRight hwInt hPres
    (inv_pos.mpr hp₀) (fun y hy => hρRange y (hInc hy)) hGamma
    mass Mmass Mγ hMmass hMγ lift hLift hWeighted hMaterial
  have hWords := contDiffOn_one_transportSpatialWords_of_spatialTensors isOpen_Ioo
    (fun t ht => hvx ⟨t,Ioo_subset_Icc_self ht⟩) (fun j => (hvjets j).mono hInc)
  obtain ⟨CmatW,hCM,hCMrep,hCMcap⟩ :=
    hFixedMatrix hR haw v c γ hVint.continuousOn hAvel (hΓc.continuousOn.mono (hInc.trans hSlabPhys))
      hvx hcx hγSlice Bg Γ E hBg' hΓ hBgRep hΓRep
  let Bmat := Cmat*N
  let Bv := Cvel*‖spatialSobolevTraceSize Bg (b+2)‖
  have hBmat : 0 ≤ Bmat := by dsimp only [Bmat]; positivity
  have hBv : 0 ≤ Bv := by dsimp only [Bv]; positivity
  have hBgLow (t : I) : HasSpatialWeakDerivativesTo (b+2) (fun l => Bg l t) :=
    fun l d h => hBg' t l d (h.trans_le (by omega))
  have hVwordsBg := hFixedVwords (b := b) c v ρ hcx hvx hWords Bg hBgLow hBgRep
  have hNcap (t : I) (j : ℕ) (hj : j ≤ b+2) :
      MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ N := by
    obtain ⟨hl,hn⟩ := ((pressureBackground_derivative_norms_of_SobolevTrace (b+2) Bg Γ E
      hBg' hΓ hBgRep hΓRep hvx hcx hγSlice).2 t).2.1 j hj
    exact ⟨hl,hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (hLowPos _))⟩
  have hβsmooth (t : I) : ContDiff ℝ ∞ (fun x => β (t,x)) :=
    ContDiff.inner ℝ (hvx t) (conjugatingLogGradient_contDiff aᵥ (zero_lt_one.trans_le hR))
  have hNsmall (x : ℝ) (hx : x ≤ C₀) : x*N ≤ P^g := calc
    _ ≤ P^u*P^a := mul_le_mul (hx.trans (hu.le.trans (pow_le_pow_left₀ zero_le_two hP _))) hHlow hN.le (by positivity)
    _ = P^(u+a) := (pow_add _ _ _).symm
    _ ≤ P^g := hPP (by omega)
  have hBgNorm : ‖spatialSobolevTraceSize Bg (b+2)‖ ≤ N := calc
    _ ≤ ‖spatialSobolevTraceSize Bg (b+4)‖ := norm_spatialSobolevTraceSize_monotone Bg (by omega)
    _ ≤ H (b+2) := by
      dsimp only [H,weightedInverseBackgroundSobolevNorm]
      linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),
        norm_nonneg (spatialSobolevTraceSize E (b+2))]
    _ ≤ N := le_mul_of_one_le_left (hLowPos _) (one_le_pow₀ (by norm_num))
  have hΓNorm : ‖spatialSobolevTraceSize Γ (b+3)‖ ≤ N := calc
    _ ≤ H (b+2) := by
      dsimp only [H,weightedInverseBackgroundSobolevNorm]
      linarith only [norm_nonneg (spatialSobolevTraceSize Bg (b+4)),
        norm_nonneg (spatialSobolevTraceSize E (b+2))]
    _ ≤ N := le_mul_of_one_le_left (hLowPos _) (one_le_pow₀ (by norm_num))
  have hBmatPg : Bmat ≤ P^g := hNsmall Cmat (le_max_left _ _)
  have hBvPg : Bv ≤ P^g :=
    (mul_le_mul_of_nonneg_left hBgNorm hCvel.le).trans (hNsmall Cvel ((le_max_left _ _).trans (le_max_right _ _)))
  have hBγPg : Bγ ≤ P^g :=
    (mul_le_mul_of_nonneg_left hΓNorm hCγ.le).trans (hNsmall Cγ ((le_max_right _ _).trans (le_max_right _ _)))
  have hKin := hRecovery (aᵥ := aᵥ) (R := R) hT hP hr hk hκ hCinv hCβ (zero_le_one.trans hLv)
      hCinvP (hκP.trans (hPP hag)) hJmaxP hTπ hm hmb Φ v hXmeas hYmeas
      (fun j => (hXjets j).mono hInc) (fun j => (hYjets j).mono hInc) (fun j => (hvjets j).mono hInc) hXs hvx
      hdX hdX (zero_le_one.trans hJX) (zero_le_one.trans hJX) hGeomX hGeomY J hcx hβsmooth
      (fun j => (hρjets j).mono hInc) (fun j => (hβjets j).mono hInc)
      hPres hMassMeas hMassPos (fun t ht x => hw (t,x) ⟨ht,mem_univ x⟩)
      hX.continuousOn hY.continuousOn (hρ.continuousOn.mono hSlabPhys) hwc.continuousOn
      (hY.mono hInc) hVint (hc.mono (hInc.trans hSlabPhys)) hMInv hcm
      hDiv.continuousOn (hΓc.continuousOn.mono (hInc.trans hSlabPhys)) hGamma hFlow.path_rate hMassRate
      hChange hWords hcRan hCurvIdentity flow mass hIsUnit hJacInv K B hK hKquad hB hβA hPoincare hκBound
      hMm hA hAmax hVel hNsrc hNmat (hNmatP.trans (hPP hPiolag)) hNread
      (fun t => (hPiola t).1) (fun t => (hPiola t).2.1) (fun t => (hPiola t).2.2)
      hβMem hHalfΓ Bg (fun t l e hl => hBg' t l e (hl.trans_le (by omega))) hBgRep
      hN hBv hBγ hBmat hNcap (fun k l _ hl => hVwordsBg k l (hl.trans hmb)) hΓcap CmatW hCM hCMrep
      (fun k l hl => hCMcap k l (hl.trans hmb)) G₀ G₁ hDouble U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep
  obtain ⟨Nout,Q,Dz,Z,Vq,U,rate,disp,hNout,hQ,hDz,hDzBd,hZ,hZ₀,hV₀,hSum,hU,hUr,hInit,hRr,hDsp,hReps,hUz,hRbound,hDbound⟩ := hKin
  let Fflow (J L : ℝ) := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
  let Fmat (B : ℝ) := (2:ℝ)^m*(1+(2:ℝ)^m)*B
  let Csrc := (1+(2:ℝ)^m)*Fmat (1+C*(K₀*(1+(2:ℝ)^(b+2)*Nsrc)*Nsrc))*Fflow JX (P^eFlow)
  let Cread := Fflow JX (P^eFlow)*Fmat (1+Kr*Nread)
  obtain ⟨hCS,hCR,hKcost⟩ := hKinematicBudget hP hmb (zero_le_one.trans hJX) (zero_le_one.trans hJX)
    hNsrc.le hNread (hJXP.trans (hPP hFlowg)) (hJXP.trans (hPP hFlowg)) (hPP hFlowg) (hPP hFlowg)
      (hNsrcP.trans (hPP hPiolag)) (hNreadP.trans (hPP hPiolag))
  let W := ‖spatialSobolevTraceSize U₁ m‖
  let Src := labelTimeSobolevNorm U₀ m+W
  let Hsrc := labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*W)
  let Bkin := Cread*(P^d₀*(Csrc*Hsrc))
  have hW : 0 ≤ W := norm_nonneg _
  have hU₀n := labelTimeSobolevNorm_nonneg U₀ m
  have hSrc : 0 ≤ Src := add_nonneg hU₀n hW
  have hHsrc : 0 ≤ Hsrc := by dsimp only [Hsrc]; positivity
  have hBkin : 0 ≤ Bkin := mul_nonneg hCR (mul_nonneg (by positivity) (mul_nonneg hCS hHsrc))
  have hHsrcP : Hsrc ≤ P^(b+a)*Src := by
    have h2 : (2:ℝ)^m ≤ P^b := (pow_le_pow_left₀ zero_le_two hP _).trans (hPP hmb)
    change labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*W) ≤ P^(b+a)*(labelTimeSobolevNorm U₀ m+W)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hU₀n (one_le_pow₀ hp₁)) (calc
      _ ≤ P^b*(P^a*W) := mul_le_mul h2 (mul_le_mul_of_nonneg_right ht hW) (by positivity) (by positivity)
      _ = _ := by rw [pow_add,mul_assoc])
  have hBkinP : Bkin ≤ P^(eKin+b+a)*Src := calc
    _ = (Cread*(P^d₀*Csrc))*Hsrc := by
      change Cread*(P^d₀*(Csrc*Hsrc)) = _
      simp only [mul_assoc]
    _ ≤ P^eKin*(P^(b+a)*Src) := mul_le_mul hKcost hHsrcP hHsrc (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,← Nat.add_assoc]
  let Bρ := Cρ*(P^(4*(b+3))*Real.exp (8*((b:ℝ)+3)^3)*N)
  have hBρ : 0 ≤ Bρ := by dsimp only [Bρ]; positivity
  have hBρp : Bρ ≤ P^(q+4*(b+3)+a) := calc
    _ = (Cρ*Real.exp (8*((b:ℝ)+3)^3))*P^(4*(b+3))*N := by dsimp only [Bρ]; ring
    _ ≤ P^q*P^(4*(b+3))*P^a := mul_le_mul
      (mul_le_mul_of_nonneg_right (hq.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity))
      hHlow hN.le (by positivity)
    _ = _ := by rw [pow_add,pow_add]
  have hEll : 0 ≤ ell := by dsimp only [ell]; positivity
  have hEllT : ell*(T/Real.pi) ≤ 1 := calc
    _ = Real.exp (-rMass/2) := by
      dsimp only [ell]
      field_simp [hT.ne',Real.pi_ne_zero]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (integral_nonneg fun _ => lpNorm_nonneg)) (by norm_num))
  have hin (x : ℝ) {i : ℕ} (h : x ≤ P^i*Src) (hi : i ≤ aTrace) : x ≤ P^aTrace*Src :=
    h.trans (mul_le_mul_of_nonneg_right (hPP hi) hSrc)
  have hSummed := hTraceBudget hP hT hmb hBρ hBv hBγ hBmat hW hBkin hHsrc hSrc
    (hBρp.trans (hPP hBtoTrace)) (hBvPg.trans (hPP hGtoTrace)) (hBγPg.trans (hPP hGtoTrace))
    (hBmatPg.trans (hPP hGtoTrace)) (ht.trans (hPP (hag.trans hGtoTrace)))
    (hti.trans (hPP (hag.trans hGtoTrace)))
    (((le_add_of_nonneg_left zero_le_one).trans hTπ).trans (hPP hGtoTrace)) hEll hEllT
    (le_add_of_nonneg_left hU₀n) (hin _ hBkinP hKtoTrace) (hin _ hHsrcP (by omega))
  refine ⟨U,rate,disp,hU,hUr,hRr,hDsp,hReps,?_⟩
  apply (add_le_add (add_le_add hUz hRbound) (mul_le_mul_of_nonneg_left hDbound hEll)).trans
  simpa only [Bkin,Hsrc,add_assoc] using hSummed

end ChaplyginBlowup.Acoustic
