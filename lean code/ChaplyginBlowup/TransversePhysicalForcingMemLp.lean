import ChaplyginBlowup.FiniteL2FrozenTraceContinuity
import ChaplyginBlowup.TransverseLabelAngleMeasure
import ChaplyginBlowup.NormalizedTraceMemLp

/-! Obtain the joint integrability of the differentiated force on the
manuscript's label ball and angle period. The smooth chart includes both
ends of the angle period, while the integration uses its half-open lift. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev

def transverseLabelAngleAxis : Fin 4 → Space × ℝ :=
  Fin.lastCases (0,1) fun i : Fin 3 => (axis i,0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]

set_option maxHeartbeats 3900000 in
theorem memLp_joint_normalized_transverse_frozen_forcing
    (ℓ : ℝ) {μ : Measure ℝ} {ν : Measure (transverseLabelAngleRegion ℓ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T) (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    {O : Set (Space × ℝ)} (hO : IsOpen O)
    (hCover : Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi) ⊆ O)
    (A : Space × ℝ → Trace T (E →L[ℝ] E)) (W g : Space × ℝ → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    let R (x y : Space × ℝ) := traceClmApply T (A y-A x) (W y)+g y
    let J (x : Space × ℝ) := finiteL2Trace (fun w : Fin m → Fin 4 =>
      iteratedFDerivWithin ℝ m (R x) O x (transverseLabelAngleAxis ∘ w))
    MemLp (fun z : ℝ × transverseLabelAngleRegion ℓ =>
      ‖traceExtension hT (J z.2) z.1‖ / traceExtension hT q z.1) p (μ.prod ν) := by
  intro R J
  let K := Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi)
  have hK : IsCompact K := (isCompact_closedBall (0:Space) _).prod isCompact_Icc
  have hLabel (z : transverseLabelAngleRegion ℓ) : (z : Space × ℝ) ∈ K :=
    ⟨z.property.1,Ico_subset_Icc_self z.property.2⟩
  have hJ : ContinuousOn J O :=
    continuousOn_finiteL2Trace_frozen_forcing hO transverseLabelAngleAxis A W g hA hW hg m
  have h := memLp_joint_normalized_traceExtension_of_compact_labels (μ := μ) (ν := ν) p hT q hq hK
    (Subtype.val : transverseLabelAngleRegion ℓ → _) continuous_subtype_val hLabel J (hJ.mono hCover)
  convert h.norm using 1
  funext z
  change _ = ‖(q (projIcc 0 T hT z.1))⁻¹ • traceExtension hT (J z.2) z.1‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hq _).le), inv_mul_eq_div]
  rfl

end ChaplyginBlowup.Ray
