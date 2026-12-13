import ChaplyginBlowup.ConjugatingWeightInterpolation
import ChaplyginBlowup.ClosedFlowRateLpNorm

/-! A time-rate bound with the physical weight multiplying the jet gives
the same spatial norm for the density measure used in the flow class. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

theorem weightedFlowRate_norm_of_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R : ℝ} {f : Space → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (fun x => conjugatingWeight a R x • iteratedFDeriv ℝ m f x) 2 volume ≤ ENNReal.ofReal B) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    MemLp (iteratedFDeriv ℝ m f) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m f) 2 μ ≤ B := by
  intro μ
  let χ := conjugatingWeight a R
  have hχ : Continuous χ := (conjugatingWeight_contDiff a R).continuous
  have hχ₀ (x : Space) : 0 ≤ χ x := (conjugatingWeight_pos a R x).le
  have hF := hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hEq : eLpNorm (iteratedFDeriv ℝ m f) 2 μ =
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m f x) 2 volume :=
    eLpNorm_density_sq hχ hχ₀ hF
  exact flow_norm_of_eLpNorm_bound hf m μ hB (hEq.le.trans h)

end ChaplyginBlowup.Acoustic
