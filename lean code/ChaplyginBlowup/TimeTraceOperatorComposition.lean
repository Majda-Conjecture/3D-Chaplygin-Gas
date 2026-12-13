import ChaplyginBlowup.TimeTraceBilinearApplication
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.ContinuousMap.Algebra

/-! Pointwise composition acts continuously and bilinearly on closed
operator traces, preserving the actual coefficient evaluations. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Compose two operator paths at the same time. -/
def traceOperatorComp (T : ℝ) :
    Trace T (F →L[ℝ] G) →L[ℝ] Trace T (E →L[ℝ] F) →L[ℝ] Trace T (E →L[ℝ] G) :=
  (traceClmApply T).comp ((compL ℝ E F G).compLeftContinuous ℝ (Icc (0:ℝ) T))

theorem traceOperatorComp_apply {T : ℝ} (A : Trace T (F →L[ℝ] G)) (B : Trace T (E →L[ℝ] F))
    (t : Icc (0:ℝ) T) : traceOperatorComp T A B t = (A t).comp (B t) := rfl

private theorem contDiffOn_bilinear {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set D} {n : ℕ∞ω} (B : U →L[ℝ] V →L[ℝ] W) {a : D → U} {b : D → V}
    (ha : ContDiffOn ℝ n a O) (hb : ContDiffOn ℝ n b O) :
    ContDiffOn ℝ n (fun x => B (a x) (b x)) O :=
  (B.contDiff.comp_contDiffOn ha).clm_apply hb

set_option maxHeartbeats 2500000 in
theorem contDiffOn_traceOperatorComp {T : ℝ} {O : Set D} {n : ℕ∞ω}
    {A : D → Trace T (F →L[ℝ] G)} {B : D → Trace T (E →L[ℝ] F)}
    (hA : ContDiffOn ℝ n A O) (hB : ContDiffOn ℝ n B O) :
    ContDiffOn ℝ n (fun x => traceOperatorComp T (A x) (B x)) O :=
  contDiffOn_bilinear (D := D) (U := Trace T (F →L[ℝ] G)) (V := Trace T (E →L[ℝ] F))
    (W := Trace T (E →L[ℝ] G)) (O := O) (n := n)
    (traceOperatorComp (E := E) (F := F) (G := G) T) (a := A) (b := B) hA hB

set_option maxHeartbeats 2500000 in
theorem contDiffOn_traceClmApply {T : ℝ} {O : Set D} {n : ℕ∞ω}
    {A : D → Trace T (E →L[ℝ] F)} {u : D → Trace T E}
    (hA : ContDiffOn ℝ n A O) (hu : ContDiffOn ℝ n u O) :
    ContDiffOn ℝ n (fun x => traceClmApply T (A x) (u x)) O :=
  contDiffOn_bilinear (D := D) (U := Trace T (E →L[ℝ] F)) (V := Trace T E) (W := Trace T F)
    (O := O) (n := n) (traceClmApply (E := E) (F := F) T) (a := A) (b := u) hA hu

end ChaplyginBlowup.TimeSobolev
