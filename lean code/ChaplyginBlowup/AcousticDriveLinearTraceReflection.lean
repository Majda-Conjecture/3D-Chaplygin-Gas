import ChaplyginBlowup.AcousticDriveOriginReflection
import ChaplyginBlowup.AcousticDriveSymmetricTrace

/-! Uniqueness for the actual acoustic drive identifies its reflected
trace with the trace obtained from the reflected original force. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

theorem AcousticDriveSolution.energyTrace_eq_zero_of_kineticEnergy
    {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {f : SpaceTime → ℝ} {J : SpaceTime → Space} (Z : AcousticDriveSolution T hT c v f J)
    (h : (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    Z.energyTrace = 0 := by
  have hNorm : (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact (le_add_right le_rfl).trans h
  exact norm_eq_zero.mp (le_antisymm
    (kineticTrace_norm_le_of_slice_bound Z.state Z.energyTrace (le_refl 0) Z.trace_rep hNorm)
    (norm_nonneg _))

set_option maxHeartbeats 18000000 in
theorem acousticDriveLinearTrace_commutes_originReflection
    {T : ℝ} (hT : 0 < T) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hv : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hcD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ c z)
    (hvD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ v z)
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hZero : ∀ Z : AcousticDriveSolution T hT c v 0 0, Z.energyTrace = 0)
    (S : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (hSolve : ∀ D : SlabEnergy T,
      ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D z).fst) (fun z => (D z).snd),
        Y.energyTrace = S D) :
    ∀ f, soundTraceReflection T (S f) = S (soundSlabReflection T f) := by
  intro f
  let g := soundSlabReflection T f
  let r := soundSpaceReflect
  obtain ⟨Y,hY⟩ := hSolve f
  obtain ⟨Z,hZ⟩ := hSolve g
  let U := Y.originReflection hc hv hcD hvD
  have hI : ∀ᵐ z : SpaceTime ∂(timeMeasure T).prod (volume : Measure Space), z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  have hP : (fun z => c (r z)^2*(f (r z)).fst) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => c z^2*(g z).fst := by
    filter_upwards [hI,soundSlabReflection_ae f] with z hz hg
    change g z = soundFibreReflection (f (r z)) at hg
    change c (z.1,-z.2)^2*(f (r z)).fst = _
    rw [hc z.1 hz z.2,hg,soundFibreReflection_apply]
    rfl
  have hJ : (fun z => -(f (r z)).snd) =ᵐ[(timeMeasure T).prod (volume : Measure Space)] fun z => (g z).snd := by
    filter_upwards [soundSlabReflection_ae f] with z hz
    change g z = soundFibreReflection (f (r z)) at hz
    rw [hz,soundFibreReflection_apply]
    rfl
  let C := U.congr_rhs hP hJ
  have he := C.energyTrace_eq_of_homogeneous hρ₀ hρ hSmall hZero Z
  change soundTraceReflection T Y.energyTrace = Z.energyTrace at he
  rw [hY,hZ] at he
  exact he

end ChaplyginBlowup.Acoustic
