import ChaplyginBlowup.ScaledSoundBilinearDirectMapAE
import ChaplyginBlowup.ScaledSoundExactNewtonEquation

/-! Specialize the exact Newton equation to the physical bilinear
operator on the scaled correction space. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 10000000 in
theorem scaledSoundPhysicalNewtonEquation_of_classicalCorrection
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a)
    (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (U H : ScaledSoundCorrectionSpace hT.le hf b)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s)
    (hvS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => v (t,x)))
    (hwS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => w (t,x)))
    (hcS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => c (t,x)))
    (hsS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => s (t,x)))
    (hSolve : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, soundLinearization v c w s (t,x) = -soundResidual v c (t,x)) :
    let χ := conjugatingWeight a R
    (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
    (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b H t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • energyPairMap (s (t,x),w (t,x))) →
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    angularFourierFactor • (A H+B U H+B H U) = -(angularFourierFactor • (A U+B U U)) := by
  intro χ hU hH A B
  have hB : ∀ (X Y : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T)
      (x y : Space → AcousticFibre), Continuous x → ContDiff ℝ ∞ y →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b X t : Space → AcousticFibre) =ᵐ[volume] x →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b Y t : Space → AcousticFibre) =ᵐ[volume] y →
      (B X Y t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R x y :=
    weightedSoundBilinear_ae hT.le hf ha hR b (by omega)
  exact scaledSoundNewtonEquation_of_classicalCorrection (a := a) hT hf hR b hb B hB U H v w c s
    (fun _ _ => hv.differentiable (by norm_num) _) (fun _ _ => hw.differentiable (by norm_num) _)
    (fun _ _ => hc.differentiable (by norm_num) _) (fun _ _ => hs.differentiable (by norm_num) _)
    hvS hwS hcS hsS hSolve hU hH

end ChaplyginBlowup.Acoustic
