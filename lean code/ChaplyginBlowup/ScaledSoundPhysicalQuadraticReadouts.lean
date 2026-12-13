import ChaplyginBlowup.ScaledSoundBilinearCoherentReadouts
import ChaplyginBlowup.ScaledSoundBilinearDirectMapAE
import ChaplyginBlowup.ScaledSoundSourceNewtonReadout

/-! The diagonal of the actual physical bilinear map has compatible
source lifts at each order, with the original one-order derivative cost. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 12500000 in
theorem exists_scaledSoundPhysicalQuadraticReadouts_with_NewtonCost (b : ℕ) (hb : 5 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G →
        (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) →
      let hp := zero_lt_one.trans_le hf
      ∀ u : ScaledSoundCorrectionSpace hT.le hp b,
      ∀ U : ∀ m, ScaledSoundCorrectionSpace hT.le hp (b+m),
      (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+m) (U m) =
        scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b u) →
      let B := weightedSoundBilinear hT.le hp ha (zero_lt_one.trans_le hR) b (by omega)
      ∃ S : ∀ m, ScaledSoundSourceSpace hT.le hp (b+m),
        (∀ m, scaledSoundSourceNewtonReadout hT.le hp (b+m) (S m) = angularFourierFactor • B u u) ∧
        ∀ m, ‖S m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖U (m+1)‖*‖U 0‖+‖U 0‖*‖U (m+1)‖) := by
  apply Exists.imp _ (exists_scaledSoundBilinearReadouts_with_NewtonCost b hb)
  intro C h
  rcases h with ⟨hC,hRead⟩
  constructor
  · exact hC
  intro T a R G freq hT hf hG hLog ha hUpper hR hp u U hU B
  let Z : Trace T EnergySpace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b u
  have hB (t : Icc (0:ℝ) T) (v w : Space → AcousticFibre) :
      Continuous v → ContDiff ℝ ∞ w →
      (Z t : Space → AcousticFibre) =ᵐ[volume] v →
      (Z t : Space → AcousticFibre) =ᵐ[volume] w →
      (B u u t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R v w :=
    weightedSoundBilinear_ae hT.le hp ha (zero_lt_one.trans_le hR) b (by omega) u u t v w
  apply Exists.imp _ (hRead (T := T) (a := a) (R := R) (G := G) (freq := freq)
    hT hf hG hLog ha hUpper hR Z Z (B u u) hB U U hU hU)
  intro S hS
  constructor
  · intro m
    exact congrArg (fun f : Trace T EnergySpace => angularFourierFactor • f) (hS.1 m)
  · exact hS.2

end ChaplyginBlowup.Acoustic
