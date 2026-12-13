import ChaplyginBlowup.ProjectionRow
import ChaplyginBlowup.FieldSourceNorm

/-! The unweighted Helmholtz projection is bounded on the annular source space `LE*`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic
open Helmholtz

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

/-- Every strongly measurable L²-valued input has a genuine projected output satisfying the mixed bound. -/
theorem projection_source_bound (F : ι → Fields volume) :
    AEStronglyMeasurable F τ → fieldSourceNorm τ (fun t => projection volume (F t)) ≤
      ENNReal.ofReal decayConstant * (7/3 : ℝ≥0∞) * fieldSourceNorm τ F := by
  intro hF
  let d (i j : ℤ) := ENNReal.ofReal (decayConstant * (Real.sqrt (sizeRatio i j))^3)
  let h (i : ℤ) (t : ι) := sectionSize i (F t)
  let a (i : ℤ) := timeL2 τ (h i)
  have hm (i : ℤ) : AEMeasurable (h i) τ :=
    ((continuous_sectionSize i).comp_aestronglyMeasurable hF).aemeasurable
  have hp (j : ℤ) : timeL2 τ (fun t => sectionSize j (projection volume (F t))) ≤
      ∑' i, d i j * a i := by
    calc
      _ ≤ timeL2 τ (fun t => ∑' i, d i j * h i t) :=
        timeL2_mono τ (Eventually.of_forall (fun t => projection_row j (F t)))
      _ ≤ ∑' i, timeL2 τ (fun t => d i j * h i t) :=
        timeL2_tsum_le τ _ fun i => aemeasurable_const.mul (hm i)
      _ = _ := tsum_congr fun i => timeL2_const_mul τ ENNReal.ofReal_ne_top _
  have he (j i : ℤ) : weight j * (d i j * a i) =
      ENNReal.ofReal decayConstant * (column (j-i) * (weight i * a i)) := by
    unfold d
    rw [ENNReal.ofReal_mul decayConstant_nonneg]
    calc
      _ = ENNReal.ofReal decayConstant * ((weight j * ENNReal.ofReal ((Real.sqrt (sizeRatio i j))^3)) * a i) := by ac_rfl
      _ = _ := by rw [weight_decay]; ac_rfl
  calc
    _ ≤ ∑' j, weight j * ∑' i, d i j * a i :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hp j) _
    _ = ∑' j, ENNReal.ofReal decayConstant * (∑' i, column (j-i) * (weight i * a i)) := by
      apply tsum_congr
      intro j
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr (he j)
    _ = _ := by rw [ENNReal.tsum_mul_left,sum_columns]; change _ = _ * _ * ∑' i, weight i * a i; ac_rfl

/-- The actual projection estimate for jointly measurable spacetime representatives,
with the source norm computed on the product regions `I × A_R`. -/
theorem projection_source_physical [SFinite τ] (F : ι → Fields volume)
    (H U : ι × Space → Space) : AEStronglyMeasurable F τ →
      AEStronglyMeasurable H (τ.prod volume) → AEStronglyMeasurable U (τ.prod volume) →
      (∀ᵐ t ∂τ, (fun x => H (t,x)) =ᵐ[volume] F t) →
      (∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] projection volume (F t)) →
      sourceNorm τ U ≤ ENNReal.ofReal decayConstant * (7/3 : ℝ≥0∞) * sourceNorm τ H := by
  intro hF hH hU hin hout
  rw [← fieldSourceNorm_eq_sourceNorm τ F H hH hin,
    ← fieldSourceNorm_eq_sourceNorm τ (fun t => projection volume (F t)) U hU hout]
  exact projection_source_bound τ F hF

end ChaplyginBlowup.Dyadic
