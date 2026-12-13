import ChaplyginBlowup.ProjectionDecay
import ChaplyginBlowup.SpacetimeShell

/-! For a source on one annulus, sum the contributions of its projection over all output cylinders I × A_R. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic
open Helmholtz

theorem sum_projection_column (i : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (input : ℝ≥0∞) (output : ℤ → ℝ≥0∞) (hb : ∀ j, output j ≤
      ENNReal.ofReal (C * (Real.sqrt (sizeRatio i j))^3) * input) :
    (∑' j, weight j * output j) ≤ ENNReal.ofReal C * (7/3 : ℝ≥0∞) * (weight i * input) := by
  have h (j : ℤ) : weight j * output j ≤ (ENNReal.ofReal C * (weight i * input)) * column (j-i) := by
    calc
      _ ≤ weight j * (ENNReal.ofReal (C * (Real.sqrt (sizeRatio i j))^3) * input) :=
        mul_le_mul_right (hb j) _
      _ = ENNReal.ofReal C * ((weight j * ENNReal.ofReal ((Real.sqrt (sizeRatio i j))^3)) * input) := by
        rw [ENNReal.ofReal_mul hC]; ac_rfl
      _ = _ := by rw [weight_decay]; ac_rfl
  exact (ENNReal.tsum_le_tsum h).trans_eq (by rw [ENNReal.tsum_mul_left, column_sum_at]; ac_rfl)

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) [SFinite τ]

/-- H represents the input sections, U the actual projected single-annulus sections.
The constant is independent of the time measure, source and radii. -/
theorem spacetime_projection_column (i : ℤ) (F : ι → Fields volume)
    (H U : ι × Space → Space) : AEStronglyMeasurable H (τ.prod volume) →
      AEStronglyMeasurable U (τ.prod volume) →
      (∀ᵐ t ∂τ, (fun x => H (t,x)) =ᵐ[volume] F t) →
      (∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] projection volume (restrictInput i (F t))) →
      sourceNorm τ U ≤ ENNReal.ofReal decayConstant * (7/3 : ℝ≥0∞) * (weight i * shellL2 τ H i) := by
  intro hH hU hrep hout
  apply sum_projection_column i decayConstant_nonneg
  intro j
  apply shellL2_of_timewise τ ENNReal.ofReal_ne_top hU hH
  filter_upwards [hrep,hout] with t h₁ h₂
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (s := shell j) h₂),
    eLpNorm_congr_ae (ae_restrict_of_ae (s := shell i) h₁)]
  exact projection_decay i j (F t)

end ChaplyginBlowup.Dyadic
