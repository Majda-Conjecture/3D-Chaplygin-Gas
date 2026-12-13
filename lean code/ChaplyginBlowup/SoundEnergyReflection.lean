import ChaplyginBlowup.CoupledEnergyRepresentation
import Mathlib.MeasureTheory.Group.Measure

/-! Realize the manuscript's spatial reflection as bounded linear maps on
the actual energy trace and the original slab source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Keep the scalar coordinate and negate the velocity coordinate. -/
def soundFibreReflection : AcousticFibre →L[ℝ] AcousticFibre :=
  energyPairMap.comp ((WithLp.fstL 2 ℝ ℝ Space).prod (-(WithLp.sndL 2 ℝ ℝ Space)))

theorem soundFibreReflection_apply (u : AcousticFibre) :
    soundFibreReflection u = energyPairMap (u.fst,-u.snd) := rfl

private def soundEnergyReflectionMap {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (r : E → E) (hr : MeasurePreserving r μ μ) :
    Lp AcousticFibre 2 μ →L[ℝ] Lp AcousticFibre 2 μ :=
  (soundFibreReflection.compLpL (μ := μ) 2).comp
    (Lp.compMeasurePreservingₗᵢ (E := AcousticFibre) (p := (2:ℝ≥0∞)) ℝ r hr).toContinuousLinearMap

private theorem soundEnergyReflectionMap_ae {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (r : E → E) (hr : MeasurePreserving r μ μ)
    (U : Lp AcousticFibre 2 μ) :
    (soundEnergyReflectionMap μ r hr U : E → AcousticFibre) =ᵐ[μ]
      fun x => soundFibreReflection (U (r x)) := by
  let V := Lp.compMeasurePreserving r hr U
  change (soundFibreReflection.compLpL (μ := μ) 2 V : E → AcousticFibre) =ᵐ[μ] _
  filter_upwards [soundFibreReflection.coeFn_compLpL (μ := μ) V,
    Lp.coeFn_compMeasurePreserving U hr] with x hx hV
  exact hx.trans (congrArg soundFibreReflection hV)

def soundSpatialReflection : EnergySpace →L[ℝ] EnergySpace :=
  soundEnergyReflectionMap (volume : Measure Space) (fun x => -x) (Measure.measurePreserving_neg volume)

theorem soundSpatialReflection_ae (U : EnergySpace) :
    (soundSpatialReflection U : Space → AcousticFibre) =ᵐ[volume] fun x => soundFibreReflection (U (-x)) :=
  soundEnergyReflectionMap_ae (volume : Measure Space) (fun x => -x) (Measure.measurePreserving_neg volume) U

def soundTraceReflection (T : ℝ) : Trace T EnergySpace →L[ℝ] Trace T EnergySpace :=
  soundSpatialReflection.compLeftContinuous ℝ (Icc (0:ℝ) T)

theorem soundTraceReflection_ae {T : ℝ} (U : Trace T EnergySpace) (t : Icc (0:ℝ) T) :
    (soundTraceReflection T U t : Space → AcousticFibre) =ᵐ[volume] fun x => soundFibreReflection (U t (-x)) :=
  soundSpatialReflection_ae (U t)

theorem soundSlabReflection_measurePreserving (T : ℝ) :
    MeasurePreserving (fun z : SpaceTime => (z.1,-z.2))
      ((timeMeasure T).prod (volume : Measure Space)) ((timeMeasure T).prod (volume : Measure Space)) :=
  (MeasurePreserving.id (timeMeasure T)).prod (Measure.measurePreserving_neg (volume : Measure Space))

def soundSlabReflection (T : ℝ) : SlabEnergy T →L[ℝ] SlabEnergy T :=
  soundEnergyReflectionMap ((timeMeasure T).prod (volume : Measure Space)) _
    (soundSlabReflection_measurePreserving T)

theorem soundSlabReflection_ae {T : ℝ} (U : SlabEnergy T) :
    (soundSlabReflection T U : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => soundFibreReflection (U (z.1,-z.2)) :=
  soundEnergyReflectionMap_ae _ _ (soundSlabReflection_measurePreserving T) U

end ChaplyginBlowup.Acoustic
