import ChaplyginBlowup.SpatialWeakDerivative
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! A fixed compact support converts uniform continuity of the
physical field into continuity in the whole-space Hilbert norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem memLp_compactIndicator {K : Set Space} (hK : IsCompact K) (f : Space →ᵇ E) :
    MemLp (K.indicator (f : Space → E)) 2 (volume : Measure Space) := by
  rw [memLp_indicator_iff_restrict hK.isClosed.measurableSet]
  let : IsFiniteMeasure ((volume : Measure Space).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

private def compactIndicatorSpatialL2Linear {K : Set Space} (hK : IsCompact K) :
    (Space →ᵇ E) →ₗ[ℝ] HilbertSpatialL2 E where
  toFun f := (memLp_compactIndicator hK f).toLp (K.indicator (f : Space → E))
  map_add' f g := by
    change (memLp_compactIndicator hK (f+g)).toLp (K.indicator ((f+g : Space →ᵇ E) : Space → E)) =
      (memLp_compactIndicator hK f).toLp _ + (memLp_compactIndicator hK g).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K <;> simp [hx]
  map_smul' a f := by
    change (memLp_compactIndicator hK (a • f)).toLp (K.indicator ((a • f : Space →ᵇ E) : Space → E)) =
      a • (memLp_compactIndicator hK f).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K <;> simp [hx]

/-- Multiply by the indicator of the fixed compact set and take the
whole-space L² class. For a field already supported there, the
representative agrees everywhere almost surely with the field. -/
def compactIndicatorSpatialL2 {K : Set Space} (hK : IsCompact K) :
    (Space →ᵇ E) →L[ℝ] HilbertSpatialL2 E :=
  (compactIndicatorSpatialL2Linear hK).mkContinuous
    (((volume : Measure Space) K)^((2:ℝ≥0∞).toReal⁻¹)).toReal (fun f => by
      change ‖(memLp_compactIndicator hK f).toLp (K.indicator (f : Space → E))‖ ≤ _
      rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hK.isClosed.measurableSet]
      have hb := eLpNorm_le_of_ae_bound (p := (2:ℝ≥0∞)) (μ := (volume : Measure Space).restrict K)
        (Eventually.of_forall f.norm_coe_le_norm)
      rw [Measure.restrict_apply_univ] at hb
      have hpow : ((volume : Measure Space) K)^((2:ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (hK.measure_lt_top (μ := (volume : Measure Space))).ne
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top) hb).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f)]))

theorem compactIndicatorSpatialL2_ae {K : Set Space} (hK : IsCompact K) (f : Space →ᵇ E)
    (hSupp : ∀ x ∉ K, f x = 0) : (compactIndicatorSpatialL2 hK f : Space → E) =ᵐ[volume] f := by
  change ((memLp_compactIndicator hK f).toLp _ : Space → E) =ᵐ[volume] f
  refine (memLp_compactIndicator hK f).coeFn_toLp.trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,hSupp x hx]

end ChaplyginBlowup.Seed
