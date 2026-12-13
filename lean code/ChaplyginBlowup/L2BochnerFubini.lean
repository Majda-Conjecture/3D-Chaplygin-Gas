import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Sqrt

/-! From a square-integrable field on a product to its genuine Bochner time slices. -/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

private theorem aemeasurable_of_dist_to_each {α Y : Type*} [MeasurableSpace α]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure α} {F : α → Y}
    (hF : ∀ y, AEMeasurable (fun a => dist (F a) y) μ) :
    AEMeasurable F μ := by
  have hm : NullMeasurable F μ := by
    change @Measurable (NullMeasurableSpace α μ) Y _ _ F
    apply measurable_of_isOpen
    intro U hU
    change NullMeasurableSet (F ⁻¹' U) μ
    let I := { p : Y × ℝ // Metric.ball p.1 p.2 ⊆ U }
    let B (i : I) := Metric.ball i.1.1 i.1.2
    have hcover : (⋃ i, B i) = U := by
      apply Subset.antisymm (iUnion_subset fun i => i.2)
      intro y hy
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU y hy
      exact mem_iUnion.mpr ⟨⟨(y, r), hsub⟩, Metric.mem_ball_self hr⟩
    obtain ⟨J, hJ, he⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
    rw [← hcover, ← he, preimage_iUnion₂]
    refine NullMeasurableSet.biUnion hJ ?_
    intro j _
    exact nullMeasurableSet_lt (hF j.1.1) aemeasurable_const
  exact hm.aemeasurable

section Slices

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- The (L^2) class of a spatial slice, with a zero value on exceptional slices. -/
def l2Slice (ν : Measure β) (f : α × β → E) (a : α) : Lp E 2 ν := by
  classical
  exact if h : MemLp (fun b => f (a, b)) 2 ν then h.toLp _ else 0

omit [InnerProductSpace ℝ E] in
theorem l2Slice_ae {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ a ∂μ, (l2Slice ν f a : β → E) =ᵐ[ν] fun b => f (a, b) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  filter_upwards [hf.1.prodMk_left, hi.prod_right_ae] with a hma hia
  have ha : MemLp (fun b => f (a, b)) 2 ν := (memLp_two_iff_integrable_sq_norm hma).mpr hia
  unfold l2Slice
  rw [dif_pos ha]
  exact ha.coeFn_toLp

omit [SFinite ν] in
private theorem l2_norm_sq_eq_integral (g : Lp E 2 ν) :
    ‖g‖ ^ 2 = ∫ b, ‖g b‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem l2Slice_dist_aemeasurable {f : α × β → E} (hf : MemLp f 2 (μ.prod ν))
    (g : Lp E 2 ν) : AEMeasurable (fun a => dist (l2Slice ν f a) g) μ := by
  have hgm : AEStronglyMeasurable (fun z : α × β => g z.2) (μ.prod ν) :=
    (Lp.memLp g).1.comp_snd
  have hm : AEStronglyMeasurable (fun z : α × β => ‖f z - g z.2‖ ^ 2) (μ.prod ν) :=
    (continuous_pow 2).comp_aestronglyMeasurable (hf.1.sub hgm).norm
  have hmeas := Real.continuous_sqrt.measurable.comp_aemeasurable
    (hm.integral_prod_right').aemeasurable
  refine hmeas.congr ?_
  filter_upwards [l2Slice_ae hf] with a ha
  have he : (∫ b, ‖f (a, b) - g b‖ ^ 2 ∂ν) = ‖l2Slice ν f a - g‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha, Lp.coeFn_sub (l2Slice ν f a) g] with b hb hc
    rw [hc]
    change _ = ‖l2Slice ν f a b - g b‖ ^ 2
    rw [hb]
  change Real.sqrt (∫ b, ‖f (a, b) - g b‖ ^ 2 ∂ν) = dist (l2Slice ν f a) g
  rw [he, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- Fubini identifies the full square norm with the time integral of the
square norms of actual spatial (L²) slices. -/
theorem l2Slice_energy [IsSeparable ν] [TopologicalSpace.SeparableSpace E]
    {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (l2Slice ν f) 2 μ ∧
      (∫ a, ‖l2Slice ν f a‖ ^ 2 ∂μ) = ∫ z, ‖f z‖ ^ 2 ∂μ.prod ν := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp E 2 ν) := borel _
  let _ : BorelSpace (Lp E 2 ν) := ⟨rfl⟩
  have hm : AEStronglyMeasurable (l2Slice ν f) μ :=
    (aemeasurable_of_dist_to_each (l2Slice_dist_aemeasurable hf)).aestronglyMeasurable
  have hi : Integrable (fun z => ‖f z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have he : (fun a => ‖l2Slice ν f a‖ ^ 2) =ᵐ[μ] (fun a => ∫ b, ‖f (a, b)‖ ^ 2 ∂ν) := by
    filter_upwards [l2Slice_ae hf] with a ha
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha] with b hb
    rw [hb]
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).mpr (hi.integral_prod_left.congr he.symm),
    (integral_congr_ae he).trans (integral_prod _ hi).symm⟩

end Slices

end ChaplyginBlowup
