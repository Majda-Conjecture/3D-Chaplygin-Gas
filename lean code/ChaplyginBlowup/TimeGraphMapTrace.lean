import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.TimeOperatorProduct
import ChaplyginBlowup.TimeSobolevMap

/-! A fixed bounded operator commutes with the actual Bochner time
graph and its closed-interval continuous trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem mapGraph_mem_H1 {T : ℝ} (hT : 0 < T) (A : E →L[ℝ] F)
    {w : Graph T E} (hw : w ∈ H1 (E := E) T) :
    mapGraph T A w ∈ H1 (E := F) T := by
  let M := A.compLpL 2 (timeMeasure T)
  have hZero (u : TimeL2 T E) :
      ((0 : TimeL2 T E →L[ℝ] TimeL2 T F) u : ℝ → F) =ᵐ[timeMeasure T]
        fun t => (0 : E →L[ℝ] F) (u t) := by
    simp only [zero_apply]
    exact Lp.coeFn_zero F 2 (timeMeasure T)
  have h := timeOperatorProductGraph_mem_H1 hT (fun _ => A) (fun _ => 0)
    continuousOn_const continuousOn_const (fun t _ => hasDerivAt_const t A)
    M 0 (fun u => A.coeFn_compLpL u) hZero hw
  change WithLp.toLp 2 (M w.fst,(0 : TimeL2 T E →L[ℝ] TimeL2 T F) w.fst+M w.snd) ∈ H1 T at h
  change WithLp.toLp 2 (M w.fst,M w.snd) ∈ H1 (E := F) T
  simpa only [zero_apply,zero_add] using h

omit [CompleteSpace E] in
theorem trace_eq_map_of_graphValue {T : ℝ} (hT : 0 < T)
    (L : E →L[ℝ] F) (U : Trace T E) (J : H1 (E := F) T)
    (hJ : (J : Graph T F).fst = L.compLpL 2 (timeMeasure T) (traceToLp hT.le U)) :
    trace hT J = ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T) L U := by
  apply traceToLp_injective_of_pos hT
  rw [trace_toLp hT J,hJ]
  let V := ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T) L U
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (traceToLp hT.le U),
    traceToLp_ae hT.le U,traceToLp_ae hT.le V] with t ht hU hV
  change L.compLpL 2 (timeMeasure T) (traceToLp hT.le U) t =
    traceToLp hT.le V t
  rw [ht,hU,hV] <;> rfl

theorem trace_mapGraph {T : ℝ} (hT : 0 < T)
    (A : E →L[ℝ] F) (w : H1 (E := E) T) :
    trace hT (⟨mapGraph T A w,mapGraph_mem_H1 hT A w.property⟩ : H1 (E := F) T) =
      ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T) A (trace hT w) :=
  trace_eq_map_of_graphValue hT A _ _ (by simp only [trace_toLp,mapGraph_fst])

end ChaplyginBlowup.TimeSobolev
