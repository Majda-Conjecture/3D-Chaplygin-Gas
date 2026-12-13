import ChaplyginBlowup.WeightedNewtonNegativeResidualReflection
import ChaplyginBlowup.CoupledEnergyRepresentation

/-! The Chapter 3 extension preserves the density factor on the original
slab. Both the force and the reconstructed solution can use the physical
coefficient there. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem manuscriptNewtonDensitySource_ae_of_eqOn {T a R : ℝ}
    (c c' f : SpaceTime → ℝ) (F : SpaceTime → Space) (D : SlabEnergy T)
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hSrc : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c' z)⁻¹^2*(conjugatingWeight a R z.2*f z),conjugatingWeight a R z.2 • F z)) :
    (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z),conjugatingWeight a R z.2 • F z) := by
  have hI : ∀ᵐ z : SpaceTime ∂((timeMeasure T).prod (volume : Measure Space)), z.1 ∈ Ioo (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  filter_upwards [hSrc,hI] with z hD hz
  rw [hExt (show z ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨Ioo_subset_Icc_self hz,mem_univ z.2⟩)] at hD
  exact hD

theorem manuscriptNewtonCorrectionTrace_ae_of_eqOn {T : ℝ} (hT : 0 ≤ T)
    (c c' : SpaceTime → ℝ) (W : SlabEnergy T) (U : Trace T EnergySpace)
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd) := by
  filter_upwards [hU,ae_timeInterior T] with t ht hIn
  filter_upwards [ht] with x hx
  rw [hExt (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨Ioo_subset_Icc_self hIn,mem_univ x⟩)] at hx
  exact hx

end ChaplyginBlowup.Acoustic
