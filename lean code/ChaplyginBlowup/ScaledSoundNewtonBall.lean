import ChaplyginBlowup.NewtonCarlemanOrderNorm
import ChaplyginBlowup.ScaledSlabSobolevCoherentRestrictions

/-! The Carleman ball in the iteration lies in the physical low-order
neighborhood of the same base correction. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open Newton

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 6000000 in
theorem norm_scaledSoundCorrection_le_of_carlemanOrderNorm
    {T freq radius A : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (z : ScaledSoundCorrectionSpace hT hf b) :
    let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT hf (b+m)
    let L (m : ℕ) : H m →L[ℝ] ScaledSoundCorrectionSpace hT hf b :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
    carlemanOrderNorm radius freq L z ≤ ENNReal.ofReal (Real.exp A) → ‖z‖ ≤ Real.exp A := by
  intro H L hBall
  have hL₀ (u : H 0) : ‖L 0 u‖ ≤ ‖u‖ :=
    norm_lowerScaledSlabSobolevGraph_le hT hf 2 (Nat.le_add_right b 0) u
  have hNorm := ofReal_norm_le_carlemanOrderNorm (H := H) radius freq L hL₀ z
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg A)).mp (hNorm.trans hBall)

end ChaplyginBlowup.Acoustic
