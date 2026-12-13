import ChaplyginBlowup.WeightedInverseDensityReflection
import ChaplyginBlowup.ScaledSoundCorrectionConstraint

/-! The true zero initial sound and reflection of a Chapter 3 solution
impose the corresponding closed condition on its scaled Newton lift. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9500000 in
theorem scaledSoundCorrectionConstraint_eq_zero_of_inverseReadout
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (m : ℕ)
    (c : SpaceTime → ℝ) (W : SlabEnergy T) (U : Trace T EnergySpace)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hW : soundSlabReflection T W = W)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd))
    (hInit : acousticScalarL2 (U (leftEndpoint hT.le)) = 0)
    (Z : ScaledSoundCorrectionSpace hT.le hf m)
    (hZ : ∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT.le hf 2 m t Z = U t)
    (hZInit : scaledSlabSoundInitial hT.le hf m Z = acousticScalarL2 (U (leftEndpoint hT.le))) :
    scaledSoundCorrectionConstraint hT.le hf m Z = 0 := by
  have hTrace : scaledSoundCorrectionBaseTrace hT.le hf m Z = U := by
    apply ContinuousMap.ext
    intro t
    exact (scaledSoundCorrectionBaseTrace_value hT.le hf m Z t).trans (hZ t)
  apply (scaledSoundCorrectionConstraint_eq_zero_iff hT.le hf m Z).mpr
  rw [hTrace,hZInit]
  exact ⟨(soundTraceReflection_of_weightedInverseReadout hT c W U hc hW hU).symm,hInit⟩

end ChaplyginBlowup.Acoustic
