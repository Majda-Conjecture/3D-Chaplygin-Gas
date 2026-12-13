import ChaplyginBlowup.MassHelmholtzOriginReflection
import ChaplyginBlowup.PhysicalMassProjection

/-! The even physical density preserves the same slab mass measure
used by the displacement and the pressure response. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

theorem soundMassSlabReflection_measurePreserving {T : ℝ}
    {ρ : SpaceTime → ℝ} (hρ : Measurable ρ)
    (hEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ρ (t,-x) = ρ (t,x)) :
    MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ) := by
  let σ := (timeMeasure T).prod (volume : Measure Space)
  have hI : ∀ᵐ z : SpaceTime ∂σ, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  rw [slabMassMeasure,slabVolume_eq_prod]
  exact measurePreserving_withDensity_of_ae_comp_eq (soundSlabReflection_measurePreserving T)
    (ENNReal.measurable_ofReal.comp hρ) (hI.mono fun z hz => congrArg ENNReal.ofReal (hEven z.1 hz z.2))

end ChaplyginBlowup.Acoustic
