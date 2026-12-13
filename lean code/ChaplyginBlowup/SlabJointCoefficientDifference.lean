import ChaplyginBlowup.JointSlabTranslation
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.SpatialCoefficientDifferentiation
import ChaplyginBlowup.SlabPointwiseAlgebra

/-! Genuine joint, time-measurable multipliers and their spatial differences. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

abbrev labelSlabMeasure (T : ℝ) := (timeMeasure T).prod (volume : Measure Space)

abbrev spaceFirstL2 (T : ℝ) := HilbertSpatialL2 (TimeL2 T Space)

def spaceFirstSlabEquiv (T : ℝ) : SlabFields T ≃ₗᵢ[ℝ] spaceFirstL2 T :=
  (slabL2Slices T).trans (slabSpatialSlices T)

def spaceFirstSlabMultiplier {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) : spaceFirstL2 T →L[ℝ] spaceFirstL2 T :=
  let E := spaceFirstSlabEquiv T
  E.toLinearIsometry.toContinuousLinearMap.comp
    ((boundedL2Multiplier hA).comp E.symm.toLinearIsometry.toContinuousLinearMap)

theorem spaceFirstSlabMultiplier_apply {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (f : SlabFields T) :
    spaceFirstSlabMultiplier hA (spaceFirstSlabEquiv T f) =
      spaceFirstSlabEquiv T (boundedL2Multiplier hA f) := by
  simp [spaceFirstSlabMultiplier]

set_option maxHeartbeats 2200000 in
theorem slabL2Slices_boundedL2Multiplier {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (M : SlabEndomorphism T)
    (hM : ActsAsSlabCoefficient M A) (f : SlabFields T) :
    slabL2Slices T (boundedL2Multiplier hA f) = M (slabL2Slices T f) := by
  let g := boundedL2Multiplier hA f
  let u := slabL2Slices T f
  apply Lp.ext
  filter_upwards [slabL2Slices_ae g,Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae hA f),
    slabL2Slices_ae f,hM u] with t h₁ h₂ h₃ h₄
  apply Lp.ext
  filter_upwards [h₁,h₂,h₃,h₄] with a h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg (A (t,a)) h₃).symm.trans h₄.symm))

/-- The coefficient has a true quotient along the spatial translation,
with no time derivative in its definition. -/
def slabLabelCoefficientQuotient (A : SpaceTime → Space →L[ℝ] Space) (e : Space) (h : ℝ)
    (z : SpaceTime) : Space →L[ℝ] Space :=
  h⁻¹ • (A (z.1,h • e + z.2) - A z)

theorem memLp_slabLabelCoefficientQuotient {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (e : Space) (h : ℝ) :
    MemLp (slabLabelCoefficientQuotient A e h) ∞ (labelSlabMeasure T) :=
  ((hA.comp_measurePreserving (measurePreserving_translateLabel T (h • e))).sub hA).const_smul h⁻¹

set_option maxHeartbeats 2200000 in
private theorem jointSlabQuotient_apply {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (e : Space) (h : ℝ) (f : SlabFields T) :
    h⁻¹ • (jointSlabSpatialTranslate (h • e) (boundedL2Multiplier hA f) -
      boundedL2Multiplier hA (jointSlabSpatialTranslate (h • e) f)) =
    boundedL2Multiplier (memLp_slabLabelCoefficientQuotient hA e h) (jointSlabSpatialTranslate (h • e) f) := by
  let d := h • e
  let v := jointSlabSpatialTranslate d f
  let P := boundedL2Multiplier hA
  let Q := boundedL2Multiplier (memLp_slabLabelCoefficientQuotient hA e h)
  let u := jointSlabSpatialTranslate d (P f)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul h⁻¹ (u - P v),Lp.coeFn_sub u (P v),
    jointSlabSpatialTranslate_ae d (P f), jointSlabSpatialTranslate_ae d f,
    boundedL2Multiplier_ae hA v, boundedL2Multiplier_ae (memLp_slabLabelCoefficientQuotient hA e h) v,
    (measurePreserving_translateLabel T d).quasiMeasurePreserving.ae (boundedL2Multiplier_ae hA f)]
    with z hs hd hu hv hp hq ha
  change (h⁻¹ • (u - P v)) z = h⁻¹ • (u - P v) z at hs
  change (u - P v) z = u z - P v z at hd
  change u z = P f (z.1,d + z.2) at hu
  change v z = f (z.1,d + z.2) at hv
  change P f (z.1,d + z.2) = A (z.1,d + z.2) (f (z.1,d + z.2)) at ha
  change P v z = A z (v z) at hp
  change Q v z = slabLabelCoefficientQuotient A e h z (v z) at hq
  change (h⁻¹ • (u - P v)) z = Q v z
  rw [hs,hd,hu,ha,hp,hq,← hv]
  simp only [slabLabelCoefficientQuotient,d,smul_apply,sub_apply]

set_option maxHeartbeats 1900000 in
theorem slabLabelCoefficientCommutator_eq {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (e : Space) (h : ℝ) (f : SlabFields T) :
    spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hA) (spaceFirstSlabEquiv T f) =
      spaceFirstSlabEquiv T (boundedL2Multiplier (memLp_slabLabelCoefficientQuotient hA e h)
        (jointSlabSpatialTranslate (h • e) f)) := by
  let E := spaceFirstSlabEquiv T
  let P := boundedL2Multiplier hA
  let d := h • e
  let L := spaceFirstSlabMultiplier hA
  have hs (u : SlabFields T) : translateSpatialL2 d (E u) = E (jointSlabSpatialTranslate d u) :=
    (spaceFirstSlabSlices_jointSlabSpatialTranslate d u).symm
  have hl (x : SlabFields T) : L (E x) = E (P x) := spaceFirstSlabMultiplier_apply hA x
  change h⁻¹ • (translateSpatialL2 d (L (E f)) - L (E f)) -
    L (h⁻¹ • (translateSpatialL2 d (E f) - E f)) = _
  rw [hl,hs,hs,← E.map_sub,← E.map_sub,L.map_smul,hl,P.map_sub,← smul_sub,← E.map_sub,← E.map_smul]
  have hsub : jointSlabSpatialTranslate d (P f) - P f - (P (jointSlabSpatialTranslate d f) - P f) =
      jointSlabSpatialTranslate d (P f) - P (jointSlabSpatialTranslate d f) := by abel
  rw [hsub,jointSlabQuotient_apply hA e h f]

end ChaplyginBlowup.TimeSobolev
