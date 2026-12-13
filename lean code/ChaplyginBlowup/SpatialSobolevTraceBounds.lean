import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.WeakSobolevWordInterpolation

/-! Read uniform bounds for the genuine words and finite linear
combinations in the physical continuous Sobolev norm. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

theorem spatialWordMaximum_traceSlice_le {T : ℝ} {k n : ℕ} (hk : k ≤ n)
    (U : List Space → Trace T (HilbertSpatialL2 K)) (t : Icc (0:ℝ) T) :
    spatialWordMaximum (fun w => U w t) k ≤ ‖spatialSobolevTraceSize U n‖ := by
  unfold spatialWordMaximum
  apply Finset.sup'_le
  intro w _
  exact ((U ((List.ofFn w).map axis)).norm_coe_le_norm t).trans
    (norm_coordinate_traceWord_le_sobolevTraceSize U hk w)

theorem norm_spatialSobolevTraceSize_map_le {T : ℝ} (n : ℕ)
    (P : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 L) (U : List Space → Trace T (HilbertSpatialL2 K)) :
    ‖spatialSobolevTraceSize (fun w => P.compLeftContinuous ℝ (Icc 0 T) (U w)) n‖ ≤
      (2:ℝ)^n*(‖P‖*‖spatialSobolevTraceSize U n‖) := by
  let W (w : List Space) := P.compLeftContinuous ℝ (Icc 0 T) (U w)
  let M := ‖P‖*‖spatialSobolevTraceSize U n‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  apply spatialSobolevTraceSize_le_of_wordBounds n W hM
  intro k hk w
  apply (ContinuousMap.norm_le _ hM).mpr
  intro t
  change ‖P (U ((List.ofFn w).map axis) t)‖ ≤ M
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((U ((List.ofFn w).map axis)).norm_coe_le_norm t).trans
      (norm_coordinate_traceWord_le_sobolevTraceSize U hk w)) (norm_nonneg P))

theorem norm_spatialSobolevTraceSize_add_finsetSum_le {ι : Type*}
    {T : ℝ} (n : ℕ) (s : Finset ι)
    (V : List Space → Trace T (HilbertSpatialL2 K))
    (U : ι → List Space → Trace T (HilbertSpatialL2 K)) :
    ‖spatialSobolevTraceSize (fun w => V w+∑ i ∈ s, U i w) n‖ ≤
      (2:ℝ)^n*(‖spatialSobolevTraceSize V n‖+∑ i ∈ s, ‖spatialSobolevTraceSize (U i) n‖) := by
  apply spatialSobolevTraceSize_le_of_wordBounds n _ (by positivity)
  intro k hk w
  let J := (List.ofFn w).map axis
  refine (norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize V hk w) ?_)
  exact (norm_sum_le s (fun i => U i J)).trans
    (Finset.sum_le_sum fun i _ => norm_coordinate_traceWord_le_sobolevTraceSize (U i) hk w)

end ChaplyginBlowup.Acoustic
