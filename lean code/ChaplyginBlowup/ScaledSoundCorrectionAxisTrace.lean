import ChaplyginBlowup.ScaledSlabSobolevWordTrace
import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! The three axis derivatives read on the finite graph are the ordinary
derivatives of its smooth physical base representative. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem scaledSlabSobolevAxisTrace_ae_of_smoothBase
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q m : ℕ) (hm : 1 ≤ m)
    (V : scaledSlabSobolevGraph AcousticFibre hT hf q m) (t : Icc (0:ℝ) T)
    (v : Space → AcousticFibre) (hv : ContDiff ℝ ∞ v)
    (hv₀ : (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf q m V t : Space → AcousticFibre) =ᵐ[volume] v)
    (i : Fin 3) : (scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf q m 0 [axis i] V t :
      Space → AcousticFibre) =ᵐ[volume] directional (axis i) v := by
  have hvBase : (scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf q m 0 [] V t :
      Space → AcousticFibre) =ᵐ[volume] v := by rwa [scaledSlabSobolevWordTrace_zero_nil]
  exact (scaledSlabSobolevWordTrace_weak hT hf q m V 0 t).ae_eq_orderedDerivative_of_smoothBase
    hv hvBase [axis i] hm

end ChaplyginBlowup.Acoustic
