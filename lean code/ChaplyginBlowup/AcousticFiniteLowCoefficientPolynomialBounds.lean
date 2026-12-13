import ChaplyginBlowup.AcousticFiniteLowCoefficientBounds
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The fixed finite Sobolev data control all four coefficients used in
the ordinary acoustic source estimates by one power of the physical low
parameter. The exponent is chosen before the time slab and background.
The sound-speed lower bound uses the original power of that parameter. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- A single exponent controls the actual low coefficients from the finite
background budget. The inverse sound-speed premise retains its original
`P ^ a₀` scale. No estimate of the acoustic solution is an input. -/
theorem exists_finiteLowCoefficient_polynomial_bounds (b a₀ : ℕ) :
    ∃ aLow : ℕ, 1 ≤ aLow ∧ ∀ {T P : ℝ}, 2 ≤ P →
    ∀ {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
      (G : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → WithLp 2 (ℝ × Space)) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => γ (t,x))) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ E ≤ P^a₀ →
    (∀ (t : Icc (0:ℝ) T) x, (P^a₀)⁻¹ ≤ c (t,x)) →
    ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖v (t,x)‖ ≤ P^aLow ∧
      ‖velocityJacobian v (t,x)‖ ≤ P^aLow ∧
      |γ (t,x)| ≤ P^aLow ∧ |(c (t,x))⁻¹| ≤ P^aLow := by
  obtain ⟨Cv,Cγ,hCv,hCγ,hCoefficients⟩ := exists_finiteLowCoefficient_bounds
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (36*Cv) (12*Cγ))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨a₀+k+1,by omega,?_⟩
  intro T P hP c γ v G Γ E hG hΓ hG₀ hΓ₀ hv hγ hLow hLower t x
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hkP : (2:ℝ)^k ≤ P^k := pow_le_pow_left₀ zero_le_two hP k
  have hCvK : 36*Cv ≤ (2:ℝ)^k := (le_max_left (36*Cv) (12*Cγ)).trans hk.le
  have hCvK₀ : 12*Cv ≤ (2:ℝ)^k :=
    (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 36) hCv.le).trans hCvK
  have hCγK : 12*Cγ ≤ (2:ℝ)^k := (le_max_right (36*Cv) (12*Cγ)).trans hk.le
  let B := weightedInverseBackgroundSobolevNorm (b+2) G Γ E
  let Nv := ‖spatialSobolevTraceSize G 3‖
  let Nγ := ‖spatialSobolevTraceSize Γ 2‖
  have hB₀ : 0 ≤ B := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    positivity
  have hB : B ≤ P^a₀ :=
    (le_mul_of_one_le_left hB₀
      (one_le_pow₀ (n := b+3) (by norm_num : (1:ℝ) ≤ 3))).trans hLow
  have hNvB : Nv ≤ B := by
    have hMono : Nv ≤ ‖spatialSobolevTraceSize G ((b+2)+2)‖ :=
      norm_spatialSobolevTraceSize_monotone G (by omega)
    refine hMono.trans ?_
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ ((b+2)+1)),
      norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hNγB : Nγ ≤ B := by
    have hMono : Nγ ≤ ‖spatialSobolevTraceSize Γ ((b+2)+1)‖ :=
      norm_spatialSobolevTraceSize_monotone Γ (by omega)
    refine hMono.trans ?_
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G ((b+2)+2)),
      norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hScale {C N : ℝ} (hC : C ≤ (2:ℝ)^k) (hN₀ : 0 ≤ N) (hN : N ≤ P^a₀) :
      C*N ≤ P^(a₀+k+1) := by
    calc
      _ ≤ P^k*P^a₀ := mul_le_mul (hC.trans hkP) hN hN₀ (pow_nonneg hP₀.le _)
      _ = P^(a₀+k) := by rw [← pow_add,Nat.add_comm k a₀]
      _ ≤ _ := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
  have hActual := hCoefficients (c := c) (γ := γ) (v := v) G Γ
    hG hΓ hG₀ hΓ₀ hv hγ t x
  refine ⟨hActual.1.trans (hScale hCvK₀ (norm_nonneg _) (hNvB.trans hB)),
    hActual.2.1.trans (hScale hCvK (norm_nonneg _) (hNvB.trans hB)),
    hActual.2.2.trans (hScale hCγK (norm_nonneg _) (hNγB.trans hB)),?_⟩
  have hPa : 0 < P^a₀ := pow_pos hP₀ _
  have hc : 0 < c (t,x) := (inv_pos.mpr hPa).trans_le (hLower t x)
  have hInv : (c (t,x))⁻¹ ≤ P^a₀ := by
    have h := (inv_le_inv₀ hc (inv_pos.mpr hPa)).mpr (hLower t x)
    simpa only [inv_inv] using h
  rw [abs_of_pos (inv_pos.mpr hc)]
  exact hInv.trans (pow_le_pow_right₀ hP₁ (by omega))

end ChaplyginBlowup.Acoustic
