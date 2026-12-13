import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticCommutatorPotentials
import ChaplyginBlowup.ConjugatingWeight

/-! Supply the Chapter 3 inverse with the exact same continuous physical
forcing later used in the finite-order Newton estimate. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2700000 in
theorem weightedInverseSource_of_closedPhysicalTrace {T a R : ℝ} (hT : 0 ≤ T)
    (f : SpaceTime → ℝ) (F : SpaceTime → Space) (U : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    let I := Icc (0:ℝ) T
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
    let D (w : List Space) := traceToLp hT (U w)
    ContinuousOn P (I ×ˢ (univ : Set Space)) →
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) →
    (∀ m, HasTimeL2SpatialWeakDerivativesTo m D) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), D [] t x = P (t,x)) ∧
      AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT (U []) t : Space → AcousticFibre)) := by
  intro I χ P D hP hP₀
  have hI : ∀ᵐ t ∂timeMeasure T, t ∈ I :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hRep : ∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT (U []) t : Space → AcousticFibre) := by
    filter_upwards [hI] with t ht
    change (fun x => P (t,x)) =ᵐ[volume] (U [] (projIcc 0 T hT t) : Space → AcousticFibre)
    rw [projIcc_of_mem hT ht]
    exact (hP₀ ⟨t,ht⟩).symm
  refine ⟨fun m => (predecessor_traceToLp_spatialWord_bound hT U (hU m)).1,?_,
    continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Icc hI hP,hRep⟩
  filter_upwards [traceToLp_ae hT (U []),hRep] with t ht hp
  filter_upwards [hp] with x hx
  exact (congrArg (fun z : EnergySpace => z x) ht).trans hx.symm

end ChaplyginBlowup.Acoustic
