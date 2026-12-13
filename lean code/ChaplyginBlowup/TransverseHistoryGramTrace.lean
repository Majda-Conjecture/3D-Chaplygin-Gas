import ChaplyginBlowup.TimeTraceBilinearApplication
import ChaplyginBlowup.GramTransport
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.ContinuousMap.Algebra

/-! The pointwise Gram coefficients vary smoothly as complete time traces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

private theorem contDiffOn_diagonalBilinear {D V W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set D} {n : ℕ∞ω}
    (B : V →L[ℝ] V →L[ℝ] W) {q : D → V} (hq : ContDiffOn ℝ n q O) :
    ContDiffOn ℝ n (fun x => B (q x) (q x)) O :=
  (B.contDiff.comp_contDiffOn hq).clm_apply hq

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 9000000 in
theorem exists_transverseHistory_gramTrace {T : ℝ} {O : Set D} {n : ℕ∞ω}
    (Q : D → Trace T (E →L[ℝ] F)) (hQ : ContDiffOn ℝ n Q O) :
    ∃ G : D → Trace T (E →L[ℝ] E), ContDiffOn ℝ n G O ∧
      ∀ x t, G x t = gramOperator (Q x t) := by
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let P := (compL ℝ E F E).comp adj
  let P₀ := P.compLeftContinuous ℝ (Icc (0:ℝ) T)
  let L := (traceClmApply T).comp P₀
  let G (x : D) := L (Q x) (Q x)
  have hG := contDiffOn_diagonalBilinear (V := Trace T (E →L[ℝ] F))
    (W := Trace T (E →L[ℝ] E)) L hQ
  exact ⟨G,hG,fun _ _ => rfl⟩

end ChaplyginBlowup.Ray
