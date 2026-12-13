import ChaplyginBlowup.FiniteL2TimeTrace
import ChaplyginBlowup.TimeTraceRestriction
import ChaplyginBlowup.TimeTraceOperatorComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Restriction to the historical time interval commutes with every word
of the same solution and with its actual frozen forcing. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem restrictTrace_finiteL2Trace {S T : ℝ} (hST : S ≤ T) (u : ι → Trace T E) :
    restrictTrace hST (finiteL2Trace u) = finiteL2Trace (fun i => restrictTrace hST (u i)) := rfl

set_option maxHeartbeats 3200000 in
theorem restrictTrace_finiteL2Trace_parameterJets {S T : ℝ} (hST : S ≤ T)
    {O : Set D} (hO : UniqueDiffOn ℝ O) {x : D} (hx : x ∈ O) (d : ι → D)
    (W : D → Trace T E) (hW : ContDiffOn ℝ ∞ W O) (m : ℕ) :
    restrictTrace hST (finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m W O x (d ∘ w))) =
      finiteL2Trace (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m (fun y => restrictTrace hST (W y)) O x (d ∘ w)) := by
  let L : Trace T E →L[ℝ] Trace S E := restrictTrace hST
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have h := L.iteratedFDerivWithin_comp_left (hW x hx) hO hx hm
  rw [restrictTrace_finiteL2Trace]
  apply congrArg finiteL2Trace
  funext w
  exact (congrArg (fun Q : D [×m]→L[ℝ] Trace S E => Q (d ∘ w)) h).symm

set_option maxHeartbeats 3200000 in
theorem restrictTrace_finiteL2Trace_frozen_forcingJets {S T : ℝ} (hST : S ≤ T)
    {O : Set D} (hO : UniqueDiffOn ℝ O) {x : D} (hx : x ∈ O) (d : ι → D)
    (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    let A₀ (y : D) := restrictTrace hST (A y)
    let W₀ (y : D) := restrictTrace hST (W y)
    let g₀ (y : D) := restrictTrace hST (g y)
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let R₀ (y : D) := traceClmApply S (A₀ y-A₀ x) (W₀ y)+g₀ y
    restrictTrace hST (finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m R O x (d ∘ w))) =
      finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m R₀ O x (d ∘ w)) := by
  intro A₀ W₀ g₀ R R₀
  have hDelta : ContDiffOn ℝ ∞ (fun y => A y-A x) O := hA.sub contDiffOn_const
  have hR : ContDiffOn ℝ ∞ R O := (contDiffOn_traceClmApply hDelta hW).add hg
  have he : (fun y => restrictTrace hST (R y)) = R₀ := by
    funext y
    apply ContinuousMap.ext
    intro t
    rfl
  rw [restrictTrace_finiteL2Trace_parameterJets hST hO hx d R hR m, he]

end ChaplyginBlowup.TimeSobolev
