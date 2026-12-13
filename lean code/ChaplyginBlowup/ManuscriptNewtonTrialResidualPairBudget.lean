import ChaplyginBlowup.ManuscriptNewtonOffShellBudget
import ChaplyginBlowup.ManuscriptFixedBackgroundBudget

/-! The fixed residual budget is read from the actual mass and
momentum-gradient traces of the trial, with the original order b+3. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem norm_residualPairSobolevTraceSize_le {T : ℝ} (n : ℕ)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) :
    ‖residualPairSobolevTraceSize n Γ E‖ ≤
      ‖spatialSobolevTraceSize Γ n‖+‖spatialSobolevTraceSize E n‖ := by
  let g := spatialSobolevTraceSize Γ n
  let e := spatialSobolevTraceSize E n
  have hD : 0 ≤ ‖g‖+‖e‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hD).mpr
  intro t
  change ‖Real.sqrt ((g t)^2+(e t)^2)‖ ≤ ‖g‖+‖e‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left hD).mpr
  have hG := pow_le_pow_left₀ (norm_nonneg (g t)) (g.norm_coe_le_norm t) 2
  have hE := pow_le_pow_left₀ (norm_nonneg (e t)) (e.norm_coe_le_norm t) 2
  rw [Real.norm_eq_abs,sq_abs] at hG hE
  nlinarith only [hG,hE,mul_nonneg (norm_nonneg g) (norm_nonneg e)]

set_option maxHeartbeats 17000000 in
theorem exists_manuscriptNewtonTrialResidualPairBudget
    (b dLow : ℕ) (hb : 3 ≤ b) :
    let n := b+3
    let k := (8+2*dLow)*(n+1)^2+dLow
    ∃ C : ℝ, 0 < C ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (U V : List Space → Trace T EnergySpace),
      let z (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
      (∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
      (∀ t, ContDiff ℝ ∞ (z t)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => (soundResidual v c (t,x)).1)) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) →
      (∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U l)) (V l t) (Icc 0 T) t) →
      ‖spatialSobolevTraceSize U (b+6)‖ ≤ P^dLow →
      ‖spatialSobolevTraceSize V (b+4)‖ ≤ P^dLow →
      ∃ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => E l t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun q => (c q)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun q => (c q)⁻¹) v) (t,x))) ∧
        ‖residualPairSobolevTraceSize n Γ E‖ ≤ C*P^k := by
  intro n k
  let data := exists_manuscriptOffShellNewtonTraces_with_order_budget b dLow hb
  let A := data.choose
  rcases data.choose_spec with ⟨hA,hTraces⟩
  let C := 3*A*Real.exp (127*((n:ℝ)+1)^3)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro T P hT hP c v U V z hDiff hc hz hRes hRange hU hV hU₀ hV₀ hTime hUP hVP
  have hUl := (norm_spatialSobolevTraceSize_monotone U (show b+1 ≤ b+6 by omega)).trans hUP
  have hVl := (norm_spatialSobolevTraceSize_monotone V (show b ≤ b+4 by omega)).trans hVP
  obtain ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,hInverse⟩ :=
    @hTraces T P hT hP c v U V hDiff hc hz hRes hRange hU hV hU₀ hV₀ hTime hUl hVl
  refine ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,?_⟩
  have hUn : ‖spatialSobolevTraceSize U (n+2)‖ ≤ P^dLow :=
    (norm_spatialSobolevTraceSize_monotone U (show n+2 ≤ b+6 by dsimp only [n]; omega)).trans hUP
  have hVn : ‖spatialSobolevTraceSize V (n+1)‖ ≤ P^dLow := hVP
  have hFactor : 1+‖spatialSobolevTraceSize U (n+2)‖+‖spatialSobolevTraceSize V (n+1)‖ ≤ 3*P^dLow := by
    have hPpow : 1 ≤ P^dLow := one_le_pow₀ (one_le_two.trans hP)
    linarith only [hPpow,hUn,hVn]
  calc
    _ ≤ ‖spatialSobolevTraceSize Γ n‖+‖spatialSobolevTraceSize E n‖ :=
      norm_residualPairSobolevTraceSize_le n Γ E
    _ ≤ weightedInverseBackgroundSobolevNorm n U Γ E := by
      unfold weightedInverseBackgroundSobolevNorm
      have hΓn := norm_spatialSobolevTraceSize_monotone Γ (Nat.le_add_right n 1)
      linarith only [norm_nonneg (spatialSobolevTraceSize U (n+2)),hΓn]
    _ ≤ A*P^((8+2*dLow)*(n+1)^2)*Real.exp (127*((n:ℝ)+1)^3)*(3*P^dLow) :=
      (hInverse n (Nat.le_add_right b 3)).trans
        (mul_le_mul_of_nonneg_left hFactor (by positivity))
    _ = C*P^k := by dsimp only [C,k]; rw [pow_add]; ring

end ChaplyginBlowup.Acoustic
