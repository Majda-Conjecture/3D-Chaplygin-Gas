import ChaplyginBlowup.AcousticFiniteMomentumBessel
import ChaplyginBlowup.AcousticFixedMomentumAdjoint
import ChaplyginBlowup.AcousticFixedPredecessorPressure

/-! The original momentum residual before applying the Bessel multiplier. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

set_option maxRecDepth 5000 in
set_option maxHeartbeats 15500000 in
/-- The pressure gradient minus the adjoint velocity Jacobian on the same acoustic solution. -/
theorem PhysicalInverseSpatialReadout.exists_fixedMomentumResidual_timeJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let H (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) H Y.source →
    ∃ H : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H i [] t x =
        (((Y.source.q (t,x)-(velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) i : ℝ) : ℂ)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) ∧
      ∀ i (w : List (Fin 3)), w.length ≤ n →
        ‖H i (w.map axis)‖ ≤ P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n) := by
  obtain ⟨d₀,hPressure⟩ := PhysicalInverseSpatialReadout.exists_fixed_predecessorPressure A b a₀
  obtain ⟨d₁,hAdjoint⟩ := PhysicalInverseSpatialReadout.exists_fixedMomentumAdjoint_timeJets b a₀
  let m := max d₀ d₁
  refine ⟨m+1,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' γ β v X F J' G J Y prev I τ
    hCont hc hv hγ hRange Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ H hMass
  obtain ⟨hρ,hD,Q,Yp,hRho,hRaw,hRawNorm,hGradient⟩ :=
    hPressure hT hP hR ha hT₀ hn J Y prev hCont hc hv hγ hRange Bg Γ E
      hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass
  have hBackground : (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (3:ℝ)^(b+3))).trans hLow
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  obtain ⟨B,hB,hBx,hBnorm⟩ := hAdjoint hT hP hT₀ hn J Y prev hc hv Bg hBg hBg₀ hBackground
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
  have hSrc₁ := weightedInverseSourceSobolevNorm_nonneg src n
  let K := weightedInverseSourceSobolevNorm src n+prev.sobolevSize n
  have hK : 0 ≤ K := add_nonneg hSrc₁ hPrev
  obtain ⟨V,hV,hVweak,hVnorm⟩ := Yp.exists_pressureGradient_sub_timeJets B hB hBnorm
  refine ⟨V,?_,hVweak,?_⟩
  · intro i
    filter_upwards [hV i,hBx] with t ht hb
    filter_upwards [ht,hb] with x hx h
    rw [hx,h]
  · intro i w hw
    have hG : labelTimeSobolevNorm Yp.gradient n ≤ P^m*K :=
      hGradient.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (le_max_left _ _)) hK)
    have hB' : P^d₁*prev.sobolevSize n ≤ P^m*K :=
      mul_le_mul (pow_le_pow_right₀ hP₁ (le_max_right _ _))
        (le_add_of_nonneg_left hSrc₁) hPrev (pow_nonneg hP₀ _)
    calc
      _ ≤ labelTimeSobolevNorm Yp.gradient n+P^d₁*prev.sobolevSize n := hVnorm i w hw
      _ ≤ P^m*K+P^m*K := add_le_add hG hB'
      _ = (P^m*2)*K := by ring
      _ ≤ (P^m*P)*K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (pow_nonneg hP₀ _)) hK
      _ = _ := by rw [pow_succ]

end ChaplyginBlowup.Acoustic
