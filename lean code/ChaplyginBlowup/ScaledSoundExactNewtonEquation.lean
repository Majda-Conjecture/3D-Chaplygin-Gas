import ChaplyginBlowup.WeightedSoundNewtonDerivativeTrace
import ChaplyginBlowup.WeightedNewtonInteriorStepIdentity

/-! A classical correction for the negative physical residual solves the
Newton equation on the same closed, Fourier-normalized residual trace. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 14000000 in
theorem scaledSoundNewtonEquation_of_classicalCorrection
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (B : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ]
      ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace)
    (hB : ∀ (U V : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
      Continuous u → ContDiff ℝ ∞ v →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v →
      (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v)
    (U H : ScaledSoundCorrectionSpace hT.le hf b)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x))
    (hw : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ w (t,x))
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hs : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ s (t,x))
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
    angularFourierFactor • (A H+B U H+B H U) = -(angularFourierFactor • (A U+B U U)) := by
  intro χ hU hH A
  let N : Trace T EnergySpace := A U+B U U
  let D : Trace T EnergySpace := A H+B U H+B H U
  have hN (t : Icc (0:ℝ) T) : (N t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1) :=
    weightedSoundNewtonTrace_ae_physicalResidual (a := a) hT hf hR b hb B hB U v c hv hc hvS hcS hU t
  have hD (t : Icc (0:ℝ) T) : (D t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1) :=
    weightedSoundNewtonDerivative_ae_linearization hT hf hR b hb B hB U H v w c s
      hv hw hc hs hvS hwS hcS hsS hU hH t
  have hEq : D = -N := weightedSoundLinearStep_eq_neg_of_interiorEquation hT a R N D v w c s
    (fun t _ => hN t) (fun t _ => hD t) hSolve
  exact (congrArg (fun f : Trace T EnergySpace => angularFourierFactor • f) hEq).trans (smul_neg _ _)

end ChaplyginBlowup.Acoustic
