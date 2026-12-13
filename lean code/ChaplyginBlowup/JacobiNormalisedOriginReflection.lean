import ChaplyginBlowup.JacobiLabelOriginReflection
import ChaplyginBlowup.CoupledPhysicalSourceReflection
import ChaplyginBlowup.JacobiPhysicalDifference

/-! The same Eulerian mass fields and labelled fields are related by
reflection through the actual particle flow. -/

noncomputable section

open Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem jacobiSource_originReflection_pullback {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ))
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (hρ : slabVolume T ≪ slabMassMeasure T ρ)
    (hOdd : ∀ᵐ t ∂timeMeasure T, ∀ a, X (t,-a) = -X (t,a))
    (G : MassSlabL2 T ρ) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      soundMassSlabReflection hR G (flowLift X (t,a)) = -G (flowLift X (t,-a)) := by
  have he := hX.ae_eq_comp (hρ.ae_le (soundMassSlabReflection_ae hR G))
  rw [slabVolume_eq_prod] at he
  filter_upwards [Measure.ae_ae_eq_curry_of_prod he,hOdd] with t ht ho
  filter_upwards [ht] with a ha
  change soundMassSlabReflection hR G (flowLift X (t,a)) = -G (t,-X (t,a)) at ha
  change soundMassSlabReflection hR G (flowLift X (t,a)) = -G (t,X (t,-a))
  rw [ho,ha]

set_option maxHeartbeats 6500000 in
theorem normalisedJacobi_originReflection {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ))
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (hρ : slabVolume T ≪ slabMassMeasure T ρ)
    (hOdd : ∀ᵐ t ∂timeMeasure T, ∀ a, X (t,-a) = -X (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    (G : MassSlabL2 T ρ) :
    L (soundMassSlabReflection hR G) = jacobiTimeReflection T (L G) := by
  apply Lp.ext
  filter_upwards [hMass,hL G,hL (soundMassSlabReflection hR G),jacobiTimeReflection_ae (L G),
    jacobiSource_originReflection_pullback hR hX hρ hOdd G] with t hm hLg hLr hTg hg
  apply Lp.ext
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hLg
  filter_upwards [hLr,hTg,hg,hNeg] with a h₀ h₁ h₂ h₃
  change L G t (-a) = pullNormalised X ρ G (t,-a) at h₃
  rw [h₀,h₁,h₃,pullNormalised,pullNormalised,hm,h₂,smul_neg]

end ChaplyginBlowup.Acoustic
