import ChaplyginBlowup.SoundEnergyReflection
import ChaplyginBlowup.PhysicalWeightErrorReflection
import ChaplyginBlowup.WeightedNeumannSymmetry

/-! The weighted Neumann perturbation preserves the actual even scalar
and odd velocity reflection on the closed physical slab. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9500000 in
theorem physicalWeightError_traceMap_commutes_reflection {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hv : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
    (hE : ∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      E U (t,x) = physicalWeightError a R c v (t,x) ((traceExtension hT U t : EnergySpace) x)) :
    ∀ U, soundSlabReflection T (E U) = E (soundTraceReflection T U) := by
  intro U
  apply Lp.ext
  apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  have hS := Measure.ae_ae_of_ae_prod (soundSlabReflection_ae (E U))
  filter_upwards [hI,hS,hE U,hE (soundTraceReflection T U)] with t ht hs hE₀ hE₁
  have hE₀' := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hE₀
  have hTrace := soundTraceReflection_ae U (projIcc 0 T hT t)
  filter_upwards [hs,hE₀',hE₁,hTrace] with x hs hE₀' hE₁ hTrace
  let X : AcousticFibre := traceExtension hT U t (-x)
  change (soundSlabReflection T (E U)) (t,x) = soundFibreReflection (E U (t,-x)) at hs
  change E U (t,-x) = physicalWeightError a R c v (t,-x) X at hE₀'
  change traceExtension hT (soundTraceReflection T U) t x = soundFibreReflection X at hTrace
  rw [hs,hE₀',hE₁,hTrace,soundFibreReflection_apply,soundFibreReflection_apply]
  have hX : energyPairMap (X.fst,X.snd) = X := WithLp.toLp_ofLp 2 X
  have hEq := physicalWeightError_reflect_apply a hR c v t x (hc t ht x) (hv t ht x) X.fst X.snd
  change _ = energyPairMap ((physicalWeightError a R c v (t,-x) (energyPairMap (X.fst,X.snd))).fst,
    -(physicalWeightError a R c v (t,-x) (energyPairMap (X.fst,X.snd))).snd) at hEq
  rw [hX] at hEq
  exact hEq.symm

theorem weightedSoundInverse_commutes_reflection {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hv : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (G L : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
    (hE : ∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      E U (t,x) = physicalWeightError a R c v (t,x) ((traceExtension hT U t : EnergySpace) x))
    (hG : ∀ f, soundTraceReflection T (G f) = G (soundSlabReflection T f))
    (hL : ∀ f, L f = G (f+E (L f)) ∧ ∀ U, U = G (f+E U) → U = L f) :
    ∀ f, soundTraceReflection T (L f) = L (soundSlabReflection T f) :=
  weightedNeumannInverse_commute G E L hL (soundTraceReflection T) (soundSlabReflection T)
    hG (physicalWeightError_traceMap_commutes_reflection hT hR c v hc hv E hE)

end ChaplyginBlowup.Acoustic
