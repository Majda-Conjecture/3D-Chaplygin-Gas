import ChaplyginBlowup.JacobiEulerianLinearTrace
import ChaplyginBlowup.WeightedInverseDensityReflection
import ChaplyginBlowup.CoupledPhysicalSourceReflection

/-! The reflected Eulerian velocity determines the same continuous trace
at all times, including the closed endpoints of the acoustic graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9000000 in
theorem jacobiEulerianTrace_commutes_originReflection {T : ℝ} (hT : 0 < T) {ρ : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ))
    (hAc : (timeMeasure T).prod (volume : Measure Space) ≪ slabMassMeasure T ρ)
    (U : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (W : MassSlabL2 T ρ →L[ℝ] Trace T SpatialL2)
    (hW : ∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x))
    (hU : ∀ g, soundMassSlabReflection hR (U g) = U (soundMassSlabReflection hR g)) :
    let J := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ∀ g, soundTraceReflection T (J g) = J (soundMassSlabReflection hR g) := by
  intro J g
  let R := soundMassSlabReflection hR
  have hGraph (f : MassSlabL2 T ρ) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (J f) (t,x) = energyPairMap (0,U f (t,x)) := by
    filter_upwards [jointEnergyTrace_ae hT.le (J f),hW f] with t ht hu
    let s := projIcc 0 T hT.le t
    filter_upwards [ht,hu,acousticVectorInsert_ae (W f s)] with x hj hw hp
    change jointEnergyTrace hT.le (J f) (t,x) = acousticVectorInsert (W f s) x at hj
    change W f s x = U f (t,x) at hw
    rw [hj,hp,hw]
  have hRU := soundMassSlabReflection_ae hR (U g)
  rw [hU g] at hRU
  have hPair := Measure.ae_ae_eq_curry_of_prod (hAc.ae_le hRU)
  have hSlab := Measure.ae_ae_of_ae_prod (soundSlabReflection_ae (jointEnergyTrace hT.le (J g)))
  apply jointEnergyTrace_injective hT
  rw [jointEnergyTrace_soundTraceReflection]
  apply Lp.ext
  apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [hGraph g,hGraph (R g),hPair,hSlab] with t h₀ h₁ hp hS
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae h₀
  filter_upwards [h₁,hp,hS,hNeg] with x h₁ hp hS hNeg
  change jointEnergyTrace hT.le (J g) (t,-x) = energyPairMap (0,U g (t,-x)) at hNeg
  change U (R g) (t,x) = -U g (t,-x) at hp
  rw [hS,hNeg,h₁,hp,soundFibreReflection_apply]
  rfl

end ChaplyginBlowup.Acoustic
