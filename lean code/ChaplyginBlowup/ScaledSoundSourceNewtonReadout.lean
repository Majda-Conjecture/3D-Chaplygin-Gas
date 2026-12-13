import ChaplyginBlowup.ScaledSlabBaseTraceFourierFactor
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization
import ChaplyginBlowup.ScaledSoundSourceFiniteCarleman

/-! The complete ambient residual space uses the Fourier-normalized
physical trace. Its gauge still reads the manuscript's source norms. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
def scaledSoundSourceNewtonReadout {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (m : ℕ) :
    ScaledSoundSourceSpace hT hf m →L[ℝ] Trace T EnergySpace :=
  angularFourierFactor • scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 1 m

set_option maxHeartbeats 4500000 in
theorem norm_scaledSoundSourceNewtonReadout_le {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (m : ℕ) (f : ScaledSoundSourceSpace hT hf m) :
    ‖scaledSoundSourceNewtonReadout hT hf m f‖ ≤ ‖f‖ :=
  norm_angularScaledSlabSobolevBaseTrace_le hT hf 1 m f

set_option maxHeartbeats 4500000 in
theorem scaledSoundSourceNewtonReadout_injective {T freq : ℝ} (hT : 0 < T)
    (hf : 0 < freq) (m : ℕ) : Function.Injective (scaledSoundSourceNewtonReadout hT.le hf m) := by
  intro f g h
  apply scaledSlabSobolevBaseTrace_injective hT hf 1 m
  have h' : angularFourierFactor • scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 m f =
    angularFourierFactor • scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 m g := h
  have he := congrArg (fun u : Trace T EnergySpace => angularFourierFactor⁻¹ • u) h'
  simpa only [smul_smul,inv_mul_cancel₀ angularFourierFactor_pos.ne',one_smul] using he

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 9500000 in
theorem carlemanOrderNorm_scaledSoundSourceNewtonReadout {T freq radius : ℝ}
    (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) (f : Trace T EnergySpace) :
    carlemanOrderNorm radius freq (fun m => scaledSoundSourceNewtonReadout hT hf (b+m))
      (angularFourierFactor • f) =
      carlemanOrderNorm radius freq (fun m => scaledSlabSobolevBaseTrace
        (E := AcousticFibre) hT hf 1 (b+m)) f := by
  let H (m : ℕ) : Type := ScaledSoundSourceSpace hT hf (b+m)
  exact carlemanOrderNorm_smul_restrict (H := H) angularFourierFactor_pos.ne' radius freq
    (fun m => scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 1 (b+m)) f

end ChaplyginBlowup.Acoustic
