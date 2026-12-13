import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.WeightedSoundResidualSmoothSolution

/-! Interpret the zero residual of the finite-base Newton limit as the
pointwise sound equation for its all-order physical readout. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 9500000 in
theorem exists_smoothSoundSolution_of_finiteCarlemanNorm_and_residual_zero
    {T freq a R radius : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b : ℕ) (hb : 2 ≤ b)
    (B : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ]
      ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace)
    (hB : ∀ (U V : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
      Continuous u → ContDiff ℝ ∞ v →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v →
      (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v)
    (U : ScaledSoundCorrectionSpace hT.le hf b)
    (hZero : weightedSoundRestLinear hT.le hf b a (zero_lt_one.trans_le hR) U+B U U = 0) :
    let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] ScaledSoundCorrectionSpace hT.le hf b :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    carlemanOrderNorm radius freq P U ≠ ⊤ →
    ∃ u : Icc (0:ℝ) T → Space → AcousticFibre,
      (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => u (projIcc 0 T hT.le z.1) z.2)
        (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
          (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
          (Icc 0 T) (t:ℝ) := by
  intro P hFinite
  obtain ⟨Z,hBase,hZ,hTime⟩ :=
    exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm (radius := radius) hT hf b U hFinite
  exact exists_smoothSoundSolution_of_weightedResidual_zero
    (a := a) (R := R) hT hf ha hUpper hR b hb B hB U Z hZ hTime hBase hZero

end ChaplyginBlowup.Acoustic
