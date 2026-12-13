import ChaplyginBlowup.AcousticFiniteLowCoefficientBounds
import ChaplyginBlowup.ManuscriptFixedBackgroundBudget
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! The true slab suprema of the velocity Jacobian and the mass residual
come from the original fixed-order Sobolev budget. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem lpNorm_top_le_of_ae {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    {μ : Measure α} {f : α → E} {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : lpNorm f ⊤ μ ≤ M := by
  classical
  by_cases hm : AEStronglyMeasurable f μ
  · simpa only [lpNorm,if_pos hm,eLpNorm_exponent_top,ENNReal.toReal_ofReal hM] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)
  · simpa only [lpNorm,if_neg hm] using hM

/-- The exponent is fixed before the time slab, the background, and the
order of the desired inverse estimate. The only Sobolev budget here is
the manuscript's paired low-order budget. -/
theorem exists_slab_low_coefficient_power_from_manuscript (b : ℕ) (dLow : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {T P : ℝ}, 2 ≤ P →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
      (G : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => γ (t,x))) →
    ∀ {eMax : ℝ}, 0 ≤ eMax →
    1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize G (b+6)‖+
      Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖+eMax ≤ P^dLow →
    lpNorm (velocityJacobian v) ⊤ (slabVolume T) ≤ P^k ∧
      lpNorm γ ⊤ (slabVolume T) ≤ P^k ∧
      weightedInverseBackgroundSobolevNorm (b+2) G Γ E ≤ 2*P^k := by
  obtain ⟨Cv,Cg,hCv,hCg,hBounds⟩ := exists_finiteLowCoefficient_bounds
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max (72*Cv) (24*Cg)) (by norm_num : (1:ℝ) < 2)
  let a := ⌈dLow⌉₊
  refine ⟨a+j+1,by omega,?_⟩
  intro T P hP c γ v G Γ E hG hΓ hG₀ hΓ₀ hv hγ eMax he hLow
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hLow' := weightedInverse_lowSize_of_manuscript_low b hP he G Γ E hLow
  let B := weightedInverseBackgroundSobolevNorm (b+2) G Γ E
  have hNv : ‖spatialSobolevTraceSize G 3‖ ≤ B := by
    have hn := norm_spatialSobolevTraceSize_monotone G (show 3 ≤ b+2+2 by omega)
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [hn,norm_nonneg (spatialSobolevTraceSize Γ (b+2+1)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hNg : ‖spatialSobolevTraceSize Γ 2‖ ≤ B := by
    have hn := norm_spatialSobolevTraceSize_monotone Γ (show 2 ≤ b+2+1 by omega)
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [hn,norm_nonneg (spatialSobolevTraceSize G (b+2+2)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hull := hj.le.trans (pow_le_pow_left₀ zero_le_two hP j)
  have scale {L N : ℝ} (hL : 0 ≤ L) (hCoef : 2*L ≤ P^j) (hN : N ≤ B) : L*N ≤ P^(a+j+1) := calc
    _ ≤ L*(2*P^a) := mul_le_mul_of_nonneg_left (hN.trans hLow') hL
    _ = P^a*(2*L) := by ring
    _ ≤ P^a*P^j := mul_le_mul_of_nonneg_left hCoef (pow_nonneg hP₀ _)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hP₁ (by omega)
  have hv' : 2*(36*Cv) ≤ P^j := by linarith only [(le_max_left (72*Cv) (24*Cg)).trans hull]
  have hg' : 2*(12*Cg) ≤ P^j := by linarith only [(le_max_right (72*Cv) (24*Cg)).trans hull]
  have point := hBounds (c := c) (v := v) (γ := γ) G Γ hG hΓ hG₀ hΓ₀ hv hγ
  refine ⟨lpNorm_top_le_of_ae (pow_nonneg hP₀ _) (ae_slab_of_forall_interior fun z hz => ?_),
    lpNorm_top_le_of_ae (pow_nonneg hP₀ _) (ae_slab_of_forall_interior fun z hz => ?_),?_⟩
  · exact (point ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2.1.trans (scale (by positivity) hv' hNv)
  · exact (point ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2.2.trans (scale (by positivity) hg' hNg)
  · exact hLow'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP₁ (by dsimp only [a]; omega)) zero_le_two)

end ChaplyginBlowup.Acoustic
