import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt

/-! Multiplication by the square root of the density converts the weighted L² energy exactly into the unweighted energy. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup

/-- Scaling by the square root of a positive density preserves the square
integral when passing from the density-weighted measure to the base measure. -/
theorem memLp_sqrt_density_energy {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {w : α → ℝ}
    (hwm : AEMeasurable w μ) (hwp : ∀ᵐ x ∂μ, 0 < w x) {f : α → E}
    (hf : MemLp f 2 (μ.withDensity (ENNReal.ofReal ∘ w))) :
    MemLp (fun x => Real.sqrt (w x) • f x) 2 μ ∧
      (∫ x, ‖Real.sqrt (w x) • f x‖ ^ 2 ∂μ) =
        ∫ x, ‖f x‖ ^ 2 ∂μ.withDensity (ENNReal.ofReal ∘ w) := by
  let d (x : α) := (w x).toNNReal
  have hdm : AEMeasurable d μ := measurable_real_toNNReal.comp_aemeasurable hwm
  have hne : ∀ᵐ x ∂μ, (ENNReal.ofReal ∘ w) x ≠ 0 :=
    hwp.mono (fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  have ha : μ ≪ μ.withDensity (ENNReal.ofReal ∘ w) :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp_aemeasurable hwm) hne
  have hsm : AEStronglyMeasurable (fun x => Real.sqrt (w x)) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hwm).aestronglyMeasurable
  have hm := hsm.smul (hf.1.mono_ac ha)
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (μ.withDensity (fun x => d x)) :=
    (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have he :
      (fun x => d x • ‖f x‖ ^ 2) =ᵐ[μ] (fun x => ‖Real.sqrt (w x) • f x‖ ^ 2) := by
    filter_upwards [hwp] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hx.le,
      NNReal.smul_def]
    change (↑((w x).toNNReal) : ℝ) * ‖f x‖ ^ 2 = _
    rw [Real.coe_toNNReal _ hx.le]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr
    (((integrable_withDensity_iff_integrable_smul₀ hdm).mp hi).congr he), ?_⟩
  calc
    _ = ∫ x, d x • ‖f x‖ ^ 2 ∂μ := integral_congr_ae he.symm
    _ = _ := (integral_withDensity_eq_integral_smul₀ hdm _).symm

end ChaplyginBlowup
