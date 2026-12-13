import ChaplyginBlowup.L2BochnerFubini

/-! Scalar products with fixed spatial tests commute with actual Bochner slicing. -/

noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

theorem l2Slice_integral_inner {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) (g : Lp E 2 ν) (a : α → ℝ)
    (hi : Integrable (fun z : α × β => a z.1 * ⟪f z, g z.2⟫) (μ.prod ν)) :
    (∫ z : α × β, a z.1 * ⟪f z, g z.2⟫ ∂μ.prod ν) =
      ∫ t, a t * ⟪l2Slice ν f t, g⟫ ∂μ := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [l2Slice_ae hf] with t ht
  rw [integral_const_mul, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx]

end ChaplyginBlowup
