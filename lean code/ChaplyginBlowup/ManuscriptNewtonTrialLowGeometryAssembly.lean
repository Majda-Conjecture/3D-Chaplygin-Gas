import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope

/-! Assemble the low geometry from the actual trial flow, residual
traces, and the two quarter margins at the fixed radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

set_option maxHeartbeats 15500000 in
theorem manuscriptNewtonTrialLowGeometry_of_closed_flow_and_residuals
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R P K κ Qnorm Q L : ℝ}
    (hT : 0 < T) (hInv : 1 ≤ Cinv) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ)
    (bLin : ℕ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (Bg : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (Φ : ℝ → Space ≃ₜ Space) (B : ℝ → ℝ) :
    let I := Icc (0:ℝ) T
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let ρ (z : SpaceTime) := (c z)⁻¹
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T c v
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    (∀ t ∈ I, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
    Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) → (∀ r ≥ 0, B r ≤ L) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B ‖x‖) →
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ ≤ ENNReal.ofReal ε →
    T*(eLpNorm B 4 μ).toReal^(4/3:ℝ) ≤ Qmax →
    (∀ x, X (0,x) = x) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    1 ≤ K → K ≤ P^dLow →
    (∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) →
    0 ≤ Qnorm → 0 ≤ Q →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z‖ ≤ Qnorm) →
    (∀ᵐ z ∂slabVolume T, ∀ h : Space, ⟪effectiveJacobiCurvature ρ v z h,h⟫ ≤ Q*‖h‖^2) →
    (T/Real.pi)*Real.exp (M/2) ≤ T → κ ≤ 1-(Q*T^2/Real.pi^2)*Real.exp M →
    2 ≤ P → Real.log P ≤ Bphys*G → 1+D+d⁻¹+(1-ν)⁻¹ ≤ P^dLow → 1+T+T⁻¹ ≤ P^dLow →
    (∀ t, HasSpatialWeakDerivativesTo (bLin+3) (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (bLin+3) (fun l => E l t)) →
    (∀ t : I, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual ρ v (t,x)) →
    (∀ t : I, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
      fun x => spatialOperatorEntries (velocityJacobian (momentumResidual ρ v) (t,x))) →
    ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
      angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ E‖)+
      eLpNorm (momentumResidual ρ v) ⊤ (slabVolume T) ≤ ENNReal.ofReal (P^dLow) →
    (let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
     ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4) →
    Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm (fun z => β z • velocityJacobian v z) ⊤
      (slabVolume T) ≤ κ/4 →
    Nonempty (ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg) := by
  intro I X Y ρ M μ β hState hB hBmono hB₀ hBL hCoeffs hBudget hMoment hStart hODE hK hKP hX hY
    hQnorm hQ hAbs hSign hPoincare hCoercivity hP hLog hSound hTime hΓ hE hGamma hMom hResidual hNeumann hDrift
  have hMass : M ≤ 2*Real.log (Real.pi*Cinv) := by
    have hRatio : 0 < T/Real.pi := div_pos hT Real.pi_pos
    have hEq : (T/Real.pi)*Real.pi = T := by field_simp
    have hExp : Real.exp (M/2) ≤ Real.pi :=
      (mul_le_mul_iff_of_pos_left hRatio).mp (hPoincare.trans_eq hEq.symm)
    have hLog' := Real.log_le_log (Real.exp_pos (M/2))
      (hExp.trans (le_mul_of_one_le_right Real.pi_pos.le hInv))
    rw [Real.log_exp] at hLog'
    linarith only [hLog']
  have hBae : ∀ᵐ z ∂slabVolume T, z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  refine ⟨{
    sound_range := hState
    envelope := B
    envelope_measurable := hB
    envelope_antitone := hBmono
    envelope_nonnegative := hB₀
    time_derivatives := fun t ht x => ⟨hCoeffs t ht x 0,hCoeffs t ht x 1⟩
    space_derivatives := fun t ht x => ⟨hCoeffs t ht x 2,hCoeffs t ht x 3⟩
    envelope_small := hBudget
    X := X
    Y := Y
    flow_initial := hStart
    flow_rate := hODE
    flow_inverse := fun t _ x => (Φ t).apply_symm_apply x
    coercivity := κ
    coercivity_lower := hκ
    curvature_norm := Qnorm
    curvature_upper := Q
    curvature_norm_nonnegative := hQnorm
    curvature_upper_nonnegative := hQ
    curvature_norm_bound := hAbs
    curvature_upper_bound := hSign
    derivative_mass_envelope := ?_
    mass_integral_bound := hMass
    parameter := P
    parameter_lower := hP
    parameter_log := hLog
    sound_parameter := hSound
    time_parameter := hTime
    neumann := hNeumann.trans (by norm_num)
    mass_envelope := fun t ht x => by rw [Real.norm_eq_abs]; exact hCoeffs t ht x 4
    envelope_cap := L
    envelope_bounded := hBL
    envelope_moment := hMoment
    Γ := Γ
    Ebg := E
    mass_trace := hΓ
    momentum_trace := hE
    mass_representative := fun t _ => hGamma t
    momentum_representative := fun t _ => hMom t
    residual_budget := hResidual
    flow_bound := K
    flow_bound_lower := hK
    flow_bound_parameter := hKP
    flow_forward_bound := hX
    flow_inverse_bound := hY
    effective_margin := hCoercivity
    drift := hDrift.trans (by linarith only [hκ₀.trans hκ])
  }⟩
  rw [← slabVolume_eq_prod]
  filter_upwards [hBae] with z hz _
  exact hCoeffs z.1 hz.1 z.2 5

end ChaplyginBlowup.Acoustic
