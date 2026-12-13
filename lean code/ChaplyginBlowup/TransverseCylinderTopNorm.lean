import ChaplyginBlowup.ProfileCylinderMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The strictly positive physical weight preserves the essential
supremum on the same label region and on the same physical period. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Ray

open Acoustic

private theorem memLp_top_and_lpNorm_eq_of_mutualAC {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {f : X → E} (hf : MemLp f ∞ μ) :
    MemLp f ∞ ν ∧ lpNorm f ∞ ν = lpNorm f ∞ μ := by
  have hAe : ae ν = ae μ := le_antisymm hνμ.ae_le hμν.ae_le
  have hEq : eLpNorm f ∞ ν = eLpNorm f ∞ μ := by
    simp only [eLpNorm_exponent_top,eLpNormEssSup,essSup,hAe]
  have hMeas : AEStronglyMeasurable f ν := AEStronglyMeasurable.mono_ac hνμ hf.aestronglyMeasurable
  refine ⟨⟨hMeas,by rw [hEq]; exact hf.eLpNorm_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm hMeas,← toReal_eLpNorm hf.aestronglyMeasurable,hEq]

theorem transverseLabelAngle_memLp_top_and_lpNorm_eq_weighted {E : Type*} [NormedAddCommGroup E]
    (ℓ a R : ℝ) (f : transverseLabelAngleRegion ℓ → E) (hf : MemLp f ∞ (transverseLabelAngleMeasure ℓ)) :
    MemLp f ∞ (transverseWeightedLabelAngleMeasure ℓ a R) ∧
      lpNorm f ∞ (transverseWeightedLabelAngleMeasure ℓ a R) = lpNorm f ∞ (transverseLabelAngleMeasure ℓ) := by
  obtain ⟨h₁,h₂⟩ := transverseLabelAngleMeasure_mutually_absolutelyContinuous ℓ a R
  exact memLp_top_and_lpNorm_eq_of_mutualAC h₁ h₂ hf

set_option maxHeartbeats 4200000 in
theorem profileCylinder_memLp_top_and_lpNorm_eq_unweighted {E : Type*} [NormedAddCommGroup E]
    (a R : ℝ) (f : Space × ℝ → E) (hf : MemLp f ∞ (profileCylinderMeasure a R)) :
    MemLp f ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm f ∞ (profileCylinderMeasure 0 R) = lpNorm f ∞ (profileCylinderMeasure a R) := by
  let ρ := fun x : Space => ENNReal.ofReal ((conjugatingWeight a R x)^2)
  let μ := (volume : Measure Space).withDensity ρ
  let ν := (volume : Measure ℝ).restrict (Ico 0 (2*Real.pi))
  have hρ : Measurable ρ := ((conjugatingWeight_contDiff a R).pow 2).continuous.measurable.ennreal_ofReal
  have hPos : ∀ᵐ x ∂(volume : Measure Space), ρ x ≠ 0 := Filter.Eventually.of_forall fun x => by
    dsimp only [ρ]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (conjugatingWeight_pos a R x) 2)
  have h₁ : μ ≪ (volume : Measure Space) := withDensity_absolutelyContinuous _ _
  have h₂ : (volume : Measure Space) ≪ μ := withDensity_absolutelyContinuous' hρ.aemeasurable hPos
  have hId : ν ≪ ν := Measure.AbsolutelyContinuous.rfl
  rw [profileCylinderMeasure_zero_weight]
  exact memLp_top_and_lpNorm_eq_of_mutualAC (h₁.prod hId) (h₂.prod hId) hf

end ChaplyginBlowup.Ray
