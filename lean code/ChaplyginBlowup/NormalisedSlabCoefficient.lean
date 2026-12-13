import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.L2OperatorField

/-! Multiplication by actual physical coefficients commutes with normalisation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1900000 in
theorem normalisedSlab_coefficient_apply {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {A : SpaceTime → Space →L[ℝ] Space} {J : SlabEndomorphism T}
    (hA : MemLp A ∞ (slabMassMeasure T ρ))
    (hJ : ActsAsSlabCoefficient J (A ∘ flowLift X)) (f : MassSlabL2 T ρ) :
    L (operatorFieldOnL2 (slabMassMeasure T ρ) (hA.toLp A) f) = J (L f) := by
  let μ := slabMassMeasure T ρ
  let M := operatorFieldOnL2 μ (hA.toLp A)
  have hLocal : ∀ᵐ y ∂μ, M f y = A y (f y) := by
    filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) f,hA.coeFn_toLp] with y hy hA
    exact hy.trans (congrArg (fun B : Space →L[ℝ] Space => B (f y)) hA)
  have hAC : slabVolume T ≪ slabMassMeasure T (lagrangianMass X ρ) :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hwm)
      (hwp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have hPull : ∀ᵐ z ∂slabVolume T, M f (flowLift X z) = A (flowLift X z) (f (flowLift X z)) :=
    hAC.ae_le (hpres.quasiMeasurePreserving.ae hLocal)
  rw [slabVolume_eq_prod] at hPull
  change L (M f) = J (L f)
  apply Lp.ext
  filter_upwards [hL (M f),hL f,hJ (L f),Measure.ae_ae_of_ae_prod hPull] with t hm hf hj hP
  apply Lp.ext
  filter_upwards [hm,hf,hj,hP] with a hm hf hj hP
  rw [hm,hj,hf]
  simp only [pullNormalised, Function.comp_apply, map_smul, hP]

end ChaplyginBlowup.Acoustic
