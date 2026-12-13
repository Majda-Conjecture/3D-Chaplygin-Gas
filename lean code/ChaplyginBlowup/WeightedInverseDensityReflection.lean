import ChaplyginBlowup.SoundEnergyReflection
import ChaplyginBlowup.ConjugatingWeight

/-! Reflection in the original density encoding and in the sound-speed
readout uses the same slab field and the same time trace. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5500000 in
theorem jointEnergyTrace_soundTraceReflection {T : ℝ} (hT : 0 ≤ T) (U : Trace T EnergySpace) :
    jointEnergyTrace hT (soundTraceReflection T U) =
      soundSlabReflection T (jointEnergyTrace hT U) := by
  apply Lp.ext
  apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  have hSlab := Measure.ae_ae_of_ae_prod (soundSlabReflection_ae (jointEnergyTrace hT U))
  filter_upwards [hSlab,jointEnergyTrace_ae hT U,
    jointEnergyTrace_ae hT (soundTraceReflection T U)] with t hSlab hu hr
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hu
  filter_upwards [hSlab,hNeg,hr,soundTraceReflection_ae U (projIcc 0 T hT t)] with x hs hn hr hTrace
  change jointEnergyTrace hT U (t,-x) = traceExtension hT U t (-x) at hn
  exact hr.trans (hTrace.trans ((congrArg soundFibreReflection hn.symm).trans hs.symm))

set_option maxHeartbeats 6500000 in
theorem soundSlabReflection_weightedDensitySource {T a R : ℝ}
    (c f : SpaceTime → ℝ) (F : SpaceTime → Space) (D : SlabEnergy T)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hf : ∀ t ∈ Icc (0:ℝ) T, ∀ x, f (t,-x) = f (t,x))
    (hF : ∀ t ∈ Icc (0:ℝ) T, ∀ x, F (t,-x) = -F (t,x))
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z),
        conjugatingWeight a R z.2 • F z)) :
    soundSlabReflection T D = D := by
  apply Lp.ext
  have hI : ∀ᵐ z : SpaceTime ∂((timeMeasure T).prod (volume : Measure Space)),
      z.1 ∈ Icc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)
  have hNeg := (soundSlabReflection_measurePreserving T).quasiMeasurePreserving.ae hD
  filter_upwards [hI,hD,hNeg,soundSlabReflection_ae D] with z hz hd hn hs
  change D (z.1,-z.2) = energyPairMap ((c (z.1,-z.2))⁻¹^2*
    (conjugatingWeight a R (-z.2)*f (z.1,-z.2)),conjugatingWeight a R (-z.2) • F (z.1,-z.2)) at hn
  have hχ : conjugatingWeight a R (-z.2) = conjugatingWeight a R z.2 := by
    simp only [conjugatingWeight,norm_neg]
  rw [hs,hd,hn,hc z.1 hz,hf z.1 hz,hF z.1 hz,hχ,soundFibreReflection_apply]
  change energyPairMap (_, -(conjugatingWeight a R z.2 • -F z)) = _
  rw [smul_neg,neg_neg]
  rfl

set_option maxHeartbeats 7500000 in
theorem soundTraceReflection_of_weightedInverseReadout {T : ℝ} (hT : 0 < T)
    (c : SpaceTime → ℝ) (W : SlabEnergy T) (U : Trace T EnergySpace)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hW : soundSlabReflection T W = W)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) :
    soundTraceReflection T U = U := by
  apply jointEnergyTrace_injective hT
  rw [jointEnergyTrace_soundTraceReflection]
  apply Lp.ext
  apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  have hReflectW := soundSlabReflection_ae W
  rw [hW] at hReflectW
  filter_upwards [hI,hU,Measure.ae_ae_of_ae_prod hReflectW,
    Measure.ae_ae_of_ae_prod (soundSlabReflection_ae (jointEnergyTrace hT.le U))] with t ht hu hw hr
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hu
  filter_upwards [hu,hw,hr,hNeg] with x hu hw hr hn
  change jointEnergyTrace hT.le U (t,-x) =
    energyPairMap (c (t,-x)^2*(W (t,-x)).fst,(W (t,-x)).snd) at hn
  change W (t,x) = soundFibreReflection (W (t,-x)) at hw
  rw [hr,hu,hn,hw,hc t ht,soundFibreReflection_apply,soundFibreReflection_apply]
  rfl

end ChaplyginBlowup.Acoustic
