import ChaplyginBlowup.AcousticCountedNorm
import ChaplyginBlowup.MorawetzPositive

/-! For the higher-order Morawetz estimate, sum the positive terms at each fixed radius before taking the supremum over radii. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

variable {A ι : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace ι]

/-- The local energy of the square-summed fields is controlled by the sum of
the Morawetz positive terms at a common radius. -/
theorem family_localEnergy_sq_le_morawetz (τ : Measure ι) [SFinite τ] {cMin cMax : ℝ}
    (h₀ : 0 < cMin) (hMax : 0 < cMax) (c : ι × Space → ℝ) (U : A → Variables ι)
    (hc : ∀ z, cMin ≤ c z ∧ c z ≤ cMax) (mc : Measurable c)
    (mp : ∀ a, Measurable (U a).p) (mq : ∀ a, Measurable (U a).q) (mu : ∀ a, Measurable (U a).potential) :
    (localEnergy τ (componentNorm fun a => (U a).size))^2 ≤
      (ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)+2*ENNReal.ofReal cMax) *
        (⨆ R : Ioi (0:ℝ), ∑ a, (bulkMass τ R c (U a) + surfaceMass τ R c (U a))) := by
  let σ := (Measure.count : Measure A).prod τ
  let C := countedField (fun _ : A => c)
  have hm (a : A) : AEStronglyMeasurable (U a).size (τ.prod volume) :=
    (((mp a).pow_const 2 |>.add ((mq a).norm.pow_const 2)).add
      (((mu a).div (continuous_norm.measurable.comp measurable_snd)).pow_const 2)).sqrt.aestronglyMeasurable
  have core := localEnergy_sq_le_morawetz σ h₀ hMax C (Variables.counted U)
    (fun z => hc (z.1.2,z.2)) (countedField_meas fun _ => mc) (countedField_meas mp)
    (countedField_meas mq) (countedField_meas mu)
  change (localEnergy σ (countedField fun a => (U a).size))^2 ≤ _ at core
  rw [countedField_localEnergy τ _ hm] at core
  have bulk (R : ℝ) : bulkMass σ R C (Variables.counted U) = ∑ a, bulkMass τ R c (U a) :=
    lintegral_countedField τ volume (fun a z =>
      ENNReal.ofReal (radialBulk R (c z)⁻¹ ((c z)^3) ((U a).p z) z.2 ((U a).q z)))
  have surf (R : ℝ) : surfaceMass σ R C (Variables.counted U) = ∑ a, surfaceMass τ R c (U a) := by
    have split (x : Space) : (∫⁻ t, surfaceDensity C (Variables.counted U) (t,x) ∂σ) =
        ∑ a, ∫⁻ t, surfaceDensity c (U a) (t,x) ∂τ :=
      lintegral_count_prod τ (fun z : A × ι => surfaceDensity c (U z.1) (z.2,x))
    have meas (a : A) : Measurable (surfaceDensity c (U a)) :=
      (mc.inv.mul ((mu a).pow_const 2)).ennreal_ofReal
    simp only [surfaceMass, split]
    rw [lintegral_finsetSum' _ (fun a _ => (meas a).lintegral_prod_left'.aemeasurable),
      Finset.mul_sum, Finset.mul_sum]
  simpa only [positiveMass, bulk, surf, ← Finset.sum_add_distrib] using core

end ChaplyginBlowup.Acoustic
