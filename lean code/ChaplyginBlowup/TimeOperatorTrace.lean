import ChaplyginBlowup.TimeOperatorProduct
import ChaplyginBlowup.TimeZeroEndpoint
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Continuous time traces commute with the true time-dependent product. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : ℝ}

theorem trace_eq_timeOperator_apply (hT : 0 < T) (A : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (u : H1 (E := E) T) (w : H1 (E := F) T)
    (h : ∀ᵐ t ∂timeMeasure T, (w : Graph T F).fst t = A t ((u : Graph T E).fst t))
    (t : Icc (0 : ℝ) T) : trace hT w t = A t (trace hT u t) := by
  let U := traceExtension hT.le (trace hT u)
  let W := traceExtension hT.le (trace hT w)
  have hU : Continuous U := (trace hT u).continuous.comp continuous_projIcc
  have hW : Continuous W := (trace hT w).continuous.comp continuous_projIcc
  have he : W =ᵐ[timeMeasure T] fun s => A s (U s) := by
    filter_upwards [h, trace_ae_eq hT u, trace_ae_eq hT w] with s hs hu hw
    change (u : Graph T E).fst s = U s at hu
    change (w : Graph T F).fst s = W s at hw
    exact hw.symm.trans (hs.trans (congrArg (A s) hu))
  have he' : W =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] fun s => A s (U s) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact he
  have hh := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne he' hW.continuousOn
    (hA.clm_apply hU.continuousOn)
  have hval := hh t.2
  change traceExtension hT.le (trace hT w) t = A t (traceExtension hT.le (trace hT u) t) at hval
  simpa only [traceExtension, projIcc_of_mem _ t.2, Subtype.eta] using hval

set_option maxHeartbeats 850000 in
/-- The time-dependent product preserves the actual two-zero-endpoint graph. -/
theorem timeOperatorProductGraph_mem_H10 (hT : 0 < T) (A B : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hAB : ∀ t ∈ Ioo 0 T, HasDerivAt A (B t) t)
    (M N : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hM : ∀ u : TimeL2 T E, (M u : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (u t))
    (hN : ∀ u : TimeL2 T E, (N u : ℝ → F) =ᵐ[timeMeasure T] fun t => B t (u t))
    {w : Graph T E} (hw : w ∈ H10 (E := E) T) : timeOperatorProductGraph M N w ∈ H10 (E := F) T := by
  let u : H10 (E := E) T := ⟨w, hw⟩
  let u₁ := H10InH1 T u
  let z : H1 (E := F) T := ⟨timeOperatorProductGraph M N w,
    timeOperatorProductGraph_mem_H1 hT A B hA hB hAB M N hM hN (H10_le_H1 T hw)⟩
  have he : ∀ᵐ t ∂timeMeasure T, (z : Graph T F).fst t = A t ((u₁ : Graph T E).fst t) := hM w.fst
  have hTrace := trace_eq_timeOperator_apply hT A hA u₁ z he
  have hz₀ := (hTrace (leftEndpoint hT.le)).trans
    (congrArg (A 0) (H10_trace_endpoints hT u).1)
  have hzT := (hTrace (rightEndpoint hT.le)).trans
    (congrArg (A T) (H10_trace_endpoints hT u).2)
  exact H1_mem_H10_of_trace_zero hT z (by simpa only [map_zero] using hz₀)
    (by simpa only [map_zero] using hzT)

end ChaplyginBlowup.TimeSobolev
