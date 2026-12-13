import ChaplyginBlowup.OuterSeedCarlemanFromSelectedCylinders

/-! The Newton forcing budget on the seed's original weighted graph.
The three time levels, both source terms and the base graph share the
same physical time and frequency. -/
noncomputable section
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 6500000 in
def SeedNewtonSourceBound {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hR : 0 < R) (b N : ℕ) (hb : 2 ≤ b) (G : ℝ)
    (base : ScaledSoundCorrectionSpace hT hf b) : Prop :=
  let low (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
  let read (m : ℕ) := scaledSoundSourceNewtonReadout hT hf (b+m)
  let A := angularFourierFactor • weightedSoundRestLinear hT hf b a hR
  let Bq := angularFourierFactor • weightedSoundBilinear hT hf ha hR b hb
  carlemanOrderNorm G freq low base+ENNReal.ofReal (freq^N)*
    carlemanOrderNorm G freq read (A base+Bq base base) ≤ ENNReal.ofReal (Real.exp (2*G))

end ChaplyginBlowup.Seed
