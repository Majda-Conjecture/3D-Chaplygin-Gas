import ChaplyginBlowup.NewtonCarlemanOrderNorm
import ChaplyginBlowup.ScaledSoundCoherentPhysicalTimeLayers

/-! The nonlinear residual measured in the full source scale determines
the actual exterior force and its strong first time rate. -/

noncomputable section

open Set
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open Newton TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 17000000 in
theorem exists_allOrderSourceTimeLayers_of_finiteCarlemanNorm
    {T freq radius : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (f : Trace T EnergySpace) :
    let L (m : ℕ) : ScaledSoundSourceSpace hT.le hf (b+m) →L[ℝ] Trace T EnergySpace :=
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+m)
    carlemanOrderNorm radius freq L f ≠ ⊤ →
    ∃ U V : List Space → Trace T EnergySpace,
      U [] = f ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
      ∀ w (t : Icc (0:ℝ) T),
        HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t := by
  intro L hFinite
  let H (m : ℕ) : Type := ScaledSoundSourceSpace hT.le hf (b+m)
  obtain ⟨Y,hY⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top
    (E := Trace T EnergySpace) (H := H) hf L f hFinite
  obtain ⟨Z,hZ,hWeak,hTime,_⟩ :=
    exists_allOrderTimeLayers_of_scaledSlabSobolevLifts (E := AcousticFibre) hT hf 1 b f Y hY
  exact ⟨Z 0,Z 1,hZ,hWeak 0,hWeak 1,fun w t => hTime 0 w t⟩

end ChaplyginBlowup.Acoustic
