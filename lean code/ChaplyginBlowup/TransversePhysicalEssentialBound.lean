import ChaplyginBlowup.TransverseLabelAngleMeasure
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The genuine label and angle measure charges every relatively open set.
Thus continuous coefficients satisfy their essential bound at all labels,
including the spatial boundary and the represented angle endpoint. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

private theorem isOpenPosMeasure_comap_of_dense_interior {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S) (hDense : S ⊆ closure (interior S))
    (μ : Measure X) [μ.IsOpenPosMeasure] :
    (Measure.comap (Subtype.val : S → X) μ).IsOpenPosMeasure := by
  constructor
  intro U hU hUn
  obtain ⟨U₀,hU₀,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨z,hz⟩ := hUn
  have hNonempty : (U₀ ∩ interior S).Nonempty := mem_closure_iff.mp (hDense z.property) U₀ hU₀ hz
  intro hZero
  rw [comap_subtype_coe_apply hS] at hZero
  apply (hU₀.inter isOpen_interior).measure_ne_zero μ hNonempty
  refine measure_mono_null ?_ hZero
  intro x hx
  exact ⟨⟨x,interior_subset hx.2⟩,hx.1,rfl⟩

theorem transverseLabelAngleMeasure_isOpenPosMeasure {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (transverseLabelAngleMeasure ℓ).IsOpenPosMeasure := by
  apply isOpenPosMeasure_comap_of_dense_interior (measurableSet_transverseLabelAngleRegion ℓ) _ volume
  let U := Metric.ball (0 : Space) (ℓ/2) ×ˢ Ioo 0 (2*Real.pi)
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
  have hSub : U ⊆ transverseLabelAngleRegion ℓ := Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Ico_self
  refine Subset.trans ?_ (closure_mono (interior_maximal hSub hU))
  change transverseLabelAngleRegion ℓ ⊆ closure (Metric.ball (0:Space) (ℓ/2) ×ˢ Ioo 0 (2*Real.pi))
  rw [closure_prod_eq, closure_ball _ (by positivity : ℓ/2 ≠ 0), closure_Ioo (ne_of_lt (by positivity : (0:ℝ) < 2*Real.pi))]
  exact Set.prod_mono subset_rfl Ico_subset_Icc_self

theorem transverseWeightedLabelAngleMeasure_isOpenPosMeasure {ℓ : ℝ} (hℓ : 0 < ℓ) (a R : ℝ) :
    (transverseWeightedLabelAngleMeasure ℓ a R).IsOpenPosMeasure := by
  have : (transverseLabelAngleMeasure ℓ).IsOpenPosMeasure := transverseLabelAngleMeasure_isOpenPosMeasure hℓ
  exact (transverseLabelAngleMeasure_mutually_absolutelyContinuous ℓ a R).1.isOpenPosMeasure

theorem transverseTimeSlabVolume_isOpenPosMeasure {T : ℝ} (hT : 0 < T) :
    (Measure.comap (Subtype.val : Icc (0:ℝ) T → ℝ) volume).IsOpenPosMeasure := by
  apply isOpenPosMeasure_comap_of_dense_interior measurableSet_Icc _ volume
  have h : Ioo (0:ℝ) T ⊆ interior (Icc 0 T) := interior_maximal Ioo_subset_Icc_self isOpen_Ioo
  exact (closure_Ioo hT.ne).symm.le.trans (closure_mono h)

theorem norm_le_of_essential_bound_of_continuous {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup E] {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → E}
    (hf : Continuous f) {M : ℝ} (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ M) (z : X) : ‖f z‖ ≤ M := by
  by_contra! hz
  have hO : IsOpen {x | M < ‖f x‖} := isOpen_lt continuous_const hf.norm
  have hP : μ {x | M < ‖f x‖} ≠ 0 := hO.measure_ne_zero μ ⟨z,hz⟩
  exact hP (by simpa only [not_le] using ae_iff.mp h)

end ChaplyginBlowup.Ray
