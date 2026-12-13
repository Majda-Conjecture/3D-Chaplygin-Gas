import ChaplyginBlowup.ManuscriptInverseContinuousSourceBounds
import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! Pay the zero-time spatial budget of the actual whole-space mean
inverse. The embedded supremum uses the same inverse at two more spatial
derivatives. The high-order loss is bounded at the finite cutoff. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 13500000 in
theorem profileMean_spatialBaseBudget_of_manuscriptInverse {T P a r : ℝ}
    (hT : 0 < T) (hP : 2 ≤ P) (ha : 0 ≤ a) (hr : 1 ≤ r)
    (b k a₀ dHigh : ℕ) (Bg : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (U F : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hsrc : ∀ m, HasTimeL2SpatialWeakDerivativesTo m src)
    (hsame : ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre))
    (hB : (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ Ebg ≤ P^a₀)
    {Fc Bc : ℝ} (hFc : 0 ≤ Fc) (hBc : 0 ≤ Bc) :
    let grow (m : ℕ) := P^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)
    let B (m : ℕ) := manuscriptBackgroundSobolevNorm m Bg Γ Ebg
    let Cbase := grow (k+b+2)*Real.sqrt T*(Fc+Bc*‖spatialSobolevTraceSize F (b+2)‖)
    (∀ m, b ≤ m → angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      grow m*(angularFourierFactor*weightedInverseSourceSobolevNorm src m+
        B m*(angularFourierFactor*weightedInverseSourceSobolevNorm src b))) →
    (∀ m, b+2 ≤ m → m ≤ k+b+2 → ‖spatialSobolevTraceSize F m‖ ≤ Fc*weight m a r) →
    (∀ m, b+2 ≤ m → m ≤ k+b+2 → B m ≤ Bc*weight m a r) →
    ∀ l ≤ k, ∀ δ ≤ 2, ‖spatialSobolevTraceSize U (l+δ)‖ ≤ Cbase*weight (l+b+2) a r := by
  intro grow B Cbase hU hSource hBackground l hl δ hδ
  let m := max (l+δ) (b+2)
  have hm₀ : b+2 ≤ m := le_max_right _ _
  have hm₁ : m ≤ l+b+2 := max_le (by omega) (by omega)
  have hm₂ : m ≤ k+b+2 := by omega
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hGrow (n : ℕ) : 0 ≤ grow n := by dsimp only [grow]; positivity
  have hMono : grow m ≤ grow (k+b+2) := by
    dsimp only [grow]
    have hDeg : dHigh*(m+1)^2 ≤ dHigh*(k+b+2+1)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hCast : (m:ℝ) ≤ (↑(k+b+2:ℕ):ℝ) := by exact_mod_cast hm₂
    exact mul_le_mul (pow_le_pow_right₀ hP₁ hDeg)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5)
        (Nat.cast_nonneg _))) (Real.exp_nonneg _) (by positivity)
  have hL : 0 ≤ ‖spatialSobolevTraceSize F (b+2)‖ := norm_nonneg _
  have hW : 0 ≤ weight m a r := by unfold DerivativeWeight.weight; positivity
  have hC : 0 ≤ Cbase := by dsimp only [Cbase]; positivity
  have hPay := (manuscriptWeightedInverse_continuous_source_bounds hT hP hm₀ Bg Γ Ebg U F src
    hF hsrc hsame hB hU).1
  calc
    ‖spatialSobolevTraceSize U (l+δ)‖ ≤ ‖spatialSobolevTraceSize U m‖ :=
      norm_spatialSobolevTraceSize_monotone U (le_max_left _ _)
    _ ≤ grow m*Real.sqrt T*(‖spatialSobolevTraceSize F m‖+B m*‖spatialSobolevTraceSize F (b+2)‖) := hPay
    _ ≤ grow m*Real.sqrt T*(Fc*weight m a r+(Bc*weight m a r)*‖spatialSobolevTraceSize F (b+2)‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (hSource m hm₀ hm₂)
        (mul_le_mul_of_nonneg_right (hBackground m hm₀ hm₂) hL)) (mul_nonneg (hGrow m) (Real.sqrt_nonneg _))
    _ ≤ Cbase*weight m a r := by
      dsimp only [Cbase]
      calc
        _ ≤ grow (k+b+2)*Real.sqrt T*(Fc*weight m a r+(Bc*weight m a r)*‖spatialSobolevTraceSize F (b+2)‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMono (Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono_order ha hr hm₁) hC

end ChaplyginBlowup.Acoustic
