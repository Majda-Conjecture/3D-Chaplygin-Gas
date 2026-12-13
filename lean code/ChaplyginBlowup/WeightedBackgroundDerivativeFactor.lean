import ChaplyginBlowup.WeightedBackgroundReciprocalConversion

/-! Transfer the single high background factor from the unweighted
Chapter 3 estimate to the two weighted physical Newton layers. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem backgroundDerivativeFactor_le_of_timeLayerNorms
    {T : ℝ} (U U₁ Z Z₁ : List Space → Trace T EnergySpace) (j : ℕ)
    (hu : ‖spatialSobolevTraceSize U (j+2)‖ ≤
      (2:ℝ)^(2*(j+2))*(2:ℝ)^(4*(j+3)^3)*‖spatialSobolevTraceSize Z (j+2)‖)
    (hu₁ : ‖spatialSobolevTraceSize U₁ (j+1)‖ ≤
      (2:ℝ)^(2*(j+1))*(2:ℝ)^(4*(j+2)^3)*‖spatialSobolevTraceSize Z₁ (j+1)‖) :
    1+‖spatialSobolevTraceSize U (j+2)‖+‖spatialSobolevTraceSize U₁ (j+1)‖ ≤
      (2:ℝ)^(2*(j+2)+4*(j+3)^3)*
        (1+‖spatialSobolevTraceSize Z (j+2)‖+‖spatialSobolevTraceSize Z₁ (j+1)‖) := by
  let H := (2:ℝ)^(2*(j+2)+4*(j+3)^3)
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h₀ : ‖spatialSobolevTraceSize U (j+2)‖ ≤ H*‖spatialSobolevTraceSize Z (j+2)‖ := by
    simpa only [H,pow_add] using hu
  have hPow : (2:ℝ)^(2*(j+1)+4*(j+2)^3) ≤ H := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (by omega))
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 3))
  have h₁ : ‖spatialSobolevTraceSize U₁ (j+1)‖ ≤ H*‖spatialSobolevTraceSize Z₁ (j+1)‖ := by
    rw [← pow_add] at hu₁
    exact hu₁.trans (mul_le_mul_of_nonneg_right hPow (norm_nonneg _))
  calc
    _ ≤ H+H*‖spatialSobolevTraceSize Z (j+2)‖+H*‖spatialSobolevTraceSize Z₁ (j+1)‖ :=
      add_le_add (add_le_add hH h₀) h₁
    _ = _ := by dsimp only [H]; ring

set_option maxHeartbeats 5500000 in
theorem backgroundDerivativeFactor_le_of_weightedTraces
    {T a R : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U U₁ Z Z₁ : List Space → Trace T EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hU₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U₁ w t))
    (hZ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => Z w t))
    (hZ₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => Z₁ w t))
    (h0 : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => (conjugatingWeight a R x)⁻¹ • Z [] t x)
    (h1 : ∀ t, (U₁ [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => (conjugatingWeight a R x)⁻¹ • Z₁ [] t x) (j : ℕ) :
    1+‖spatialSobolevTraceSize U (j+2)‖+‖spatialSobolevTraceSize U₁ (j+1)‖ ≤
      (2:ℝ)^(2*(j+2)+4*(j+3)^3)*
        (1+‖spatialSobolevTraceSize Z (j+2)‖+‖spatialSobolevTraceSize Z₁ (j+1)‖) :=
  backgroundDerivativeFactor_le_of_timeLayerNorms U U₁ Z Z₁ j
    (norm_physicalTraceSize_le_of_conjugatingWeight hT ha ha' hR U Z hU hZ h0 (j+2))
    (norm_physicalTraceSize_le_of_conjugatingWeight hT ha ha' hR U₁ Z₁ hU₁ hZ₁ h1 (j+1))

end ChaplyginBlowup.Acoustic
