import ChaplyginBlowup.ManuscriptInverseNorm

/-! The fixed jet budget in the recursive right inverse follows from
the physical low-order bound in the supplement, with a power fixed
before the Mach number, the time interval and the background. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The joint trace size for the mass residual and the gradient of the
momentum residual. The angular Fourier factor is applied to the whole pair. -/
def residualPairSobolevTraceSize {T : ℝ} (k : ℕ)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) : Trace T ℝ :=
  let g := spatialSobolevTraceSize Γ k
  let e := spatialSobolevTraceSize E k
  ⟨fun t => Real.sqrt ((g t)^2+(e t)^2),
    Real.continuous_sqrt.comp ((g.continuous.pow 2).add (e.continuous.pow 2))⟩

/-- Use the manuscript's background order b+6 and the paired residual order
b+3. The factor from the ordered derivatives only increases the fixed power. -/
theorem weightedInverse_lowSize_of_manuscript_low {T P dLow eMax : ℝ}
    (b : ℕ) (hP : 2 ≤ P) (he : 0 ≤ eMax)
    (B : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hLow : 1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize B (b+6)‖+
      Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖+eMax ≤ P ^ dLow) :
    weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ 2*(P ^ ⌈dLow⌉₊) := by
  let g := spatialSobolevTraceSize Γ (b+3)
  let e := spatialSobolevTraceSize E (b+3)
  let pair := residualPairSobolevTraceSize (b+3) Γ E
  have hPoint (t : Icc (0:ℝ) T) : ‖g t‖ ≤ pair t ∧ ‖e t‖ ≤ pair t := by
    have hSum := add_nonneg (sq_nonneg (g t)) (sq_nonneg (e t))
    constructor
    · apply (Real.le_sqrt (norm_nonneg _) hSum).mpr
      simpa only [Real.norm_eq_abs,sq_abs] using le_add_of_nonneg_right (sq_nonneg (e t))
    · apply (Real.le_sqrt (norm_nonneg _) hSum).mpr
      simpa only [Real.norm_eq_abs,sq_abs] using le_add_of_nonneg_left (sq_nonneg (g t))
  have hBound (t : Icc (0:ℝ) T) : pair t ≤ ‖pair‖ :=
    (Real.le_norm_self _).trans (pair.norm_coe_le_norm t)
  have hg : ‖g‖ ≤ ‖pair‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => (hPoint t).1.trans (hBound t)
  have he' : ‖e‖ ≤ ‖pair‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => (hPoint t).2.trans (hBound t)
  have hAngular : 1 ≤ Sobolev.angularFourierFactor := by
    unfold Sobolev.angularFourierFactor
    apply (Real.le_sqrt zero_le_one (by positivity)).mpr
    calc
      (1:ℝ)^2 ≤ (6:ℝ)^3 := by norm_num
      _ ≤ (2*Real.pi)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3
  have hbNorm := norm_spatialSobolevTraceSize_monotone B (show (b+2)+2 ≤ b+6 by omega)
  have heNorm := norm_spatialSobolevTraceSize_monotone E (show b+2 ≤ b+3 by omega)
  have hB := le_mul_of_one_le_left (norm_nonneg (spatialSobolevTraceSize B (b+6))) hAngular
  have hPair := le_mul_of_one_le_left (norm_nonneg pair) hAngular
  have hSize : weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ 2*(P ^ dLow) := by
    change 1+‖spatialSobolevTraceSize B ((b+2)+2)‖+‖g‖+‖spatialSobolevTraceSize E (b+2)‖ ≤ _
    change 1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize B (b+6)‖+
      Sobolev.angularFourierFactor*‖pair‖+eMax ≤ _ at hLow
    change ‖spatialSobolevTraceSize E (b+2)‖ ≤ ‖e‖ at heNorm
    linarith only [hbNorm,heNorm,hg,he',hB,hPair,hLow,he,norm_nonneg (spatialSobolevTraceSize B (b+6))]
  have hPCeil : P ^ dLow ≤ P ^ ⌈dLow⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hP) (Nat.le_ceil _)
  exact hSize.trans (mul_le_mul_of_nonneg_left hPCeil zero_le_two)

/-- Absorb the fixed-order word count into an exponent chosen before the
background or the forcing. -/
theorem weightedInverse_fixedBudget_of_lowSize {b a₀ : ℕ} {P N : ℝ}
    (hP : 2 ≤ P) (hN : N ≤ 2*P^a₀) :
    (3:ℝ)^(b+3)*N ≤ P^(2*(b+3)+1+a₀) := by
  have hP₀ := zero_le_two.trans hP
  have hThree : (3:ℝ) ≤ P^2 :=
    (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
  calc
    (3:ℝ)^(b+3)*N
        ≤ (3:ℝ)^(b+3)*(2*P^a₀) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ (P^2)^(b+3)*(P*P^a₀) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hThree _)
        (mul_le_mul_of_nonneg_right hP (pow_nonneg hP₀ _))
        (mul_nonneg zero_le_two (pow_nonneg hP₀ _)) (by positivity)
    _ = P^(2*(b+3)+1+a₀) := by
      rw [pow_add P (2*(b+3)+1) a₀,pow_succ P (2*(b+3)),pow_mul P 2 (b+3),mul_assoc]

end ChaplyginBlowup.Acoustic
