import ChaplyginBlowup.ScaledSoundBilinearDirectMapAE
import ChaplyginBlowup.WeightedSoundNewtonResidualTrace

/-! Identify the residual used by the iteration with the actual weighted
sound residual of its current state on the whole closed slab. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 10000000 in
theorem scaledSoundPhysicalNewtonResidual_ae
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a)
    (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (U : ScaledSoundCorrectionSpace hT.le hf b) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hv : ContDiff ℝ 2 v) (hc : ContDiff ℝ 2 c)
    (hvS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => v (t,x)))
    (hcS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => c (t,x)))
    (hU : ∀ t : Icc (0:ℝ) T,
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) :
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    ∀ t : Icc (0:ℝ) T, ((A U+B U U) t : Space → AcousticFibre)
      =ᵐ[volume] fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1) := by
  intro A B
  exact weightedSoundNewtonTrace_ae_physicalResidual hT hf hR b hb B
    (weightedSoundBilinear_ae hT.le hf ha hR b (by omega)) U v c
    (fun _ _ => hv.differentiable (by norm_num) _) (fun _ _ => hc.differentiable (by norm_num) _) hvS hcS hU

end ChaplyginBlowup.Acoustic
