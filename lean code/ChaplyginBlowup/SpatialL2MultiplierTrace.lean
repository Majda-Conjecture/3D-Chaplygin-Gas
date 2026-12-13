import ChaplyginBlowup.BoundedSpatialL2Multiplier
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.TimeSobolevTrace
import ChaplyginBlowup.TimeContinuousLinearMapDerivative

/-! Ordered coefficient fields along the closed slab act on the
physical Hilbert space, with the same time and spatial derivatives. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.TimeSobolev

variable {T : ℝ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "H" => HilbertSpatialL2 K
local notation "Mᵇ" => (Space →ᵇ (K →L[ℝ] K))

def spatialL2MultiplierTrace (A : Trace T Mᵇ) : Trace T (H →L[ℝ] H) :=
  ⟨fun t => boundedSpatialL2Multiplier (A t),boundedSpatialL2Multiplier.continuous.comp A.continuous⟩

theorem spatialL2MultiplierTrace_hasDerivWithinAt (hT : 0 ≤ T) {A B : Trace T Mᵇ}
    {t : Icc (0:ℝ) T}
    (h : HasDerivWithinAt (traceExtension hT A) (B t) (Icc 0 T) t) :
    HasDerivWithinAt (traceExtension hT (spatialL2MultiplierTrace A))
      (spatialL2MultiplierTrace B t) (Icc 0 T) t := by
  let M : Mᵇ →L[ℝ] (H →L[ℝ] H) := boundedSpatialL2Multiplier
  change HasDerivWithinAt (M ∘ traceExtension hT A) (M (B t)) (Icc 0 T) t
  exact hasDerivWithinAt_clm_postcomp M h

theorem spatialL2MultiplierTrace_norm_le (A : Trace T Mᵇ) (t : Icc (0:ℝ) T) :
    ‖spatialL2MultiplierTrace A t‖ ≤ ‖A t‖ := by
  let hA := (A t).memLp_top (μ := (volume : Measure Space))
  change ‖boundedSpatialL2Multiplier (A t)‖ ≤ ‖A t‖
  rw [boundedSpatialL2Multiplier_eq (A t) hA (fun _ => rfl)]
  exact spatialCoefficientL2_norm_le hA (norm_nonneg (A t)) (Filter.Eventually.of_forall (A t).norm_coe_le_norm)

variable [CompleteSpace K]

theorem _root_.ChaplyginBlowup.IsSpatialWeakDerivative.spatialL2MultiplierTrace
    (A : List Space → Trace T Mᵇ) (t : Icc (0:ℝ) T)
    {F : Space → K →L[ℝ] K} (hF : ContDiff ℝ ∞ F)
    (hA : ∀ l x, A l t x = orderedDerivative l F x)
    (l : List Space) {e : Space} {u v : H} (h : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialL2MultiplierTrace (A l) t u)
      (spatialL2MultiplierTrace (A l) t v+spatialL2MultiplierTrace (A (e::l)) t u) := by
  let f (j : List Space) := orderedDerivative j F
  let M (j : List Space) := (A j t).memLp_top (μ := (volume : Measure Space))
  have hM (j : List Space) : MemLp (f j) ∞ (volume : Measure Space) :=
    (M j).ae_eq (Filter.Eventually.of_forall (hA j))
  have hC : ContDiff ℝ 1 (f l) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hF.contDiffOn)).of_le (by simp)
  let D := ∑ i : Fin 3, ‖A (axis i::l) t‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => norm_nonneg (A (axis i::l) t)
  have hBound (x : Space) : ‖fderiv ℝ (f l) x‖ ≤ D := by
    apply (opNorm_le_sum_axis _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖orderedDerivative (axis i::l) F x‖ ≤ ‖A (axis i::l) t‖
    rw [← hA (axis i::l) x]
    exact (A (axis i::l) t).norm_coe_le_norm x
  have hOp (j : List Space) : TimeSobolev.spatialL2MultiplierTrace (A j) t = spatialCoefficientL2 (hM j) :=
    boundedSpatialL2Multiplier_eq (A j t) (hM j) (hA j)
  rw [hOp l,hOp (e::l)]
  exact h.coefficient_of_successor (hM l) (hM (e::l)) hC hD hBound rfl

end ChaplyginBlowup.TimeSobolev
