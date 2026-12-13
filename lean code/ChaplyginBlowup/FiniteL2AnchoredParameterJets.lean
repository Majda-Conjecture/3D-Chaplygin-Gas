import ChaplyginBlowup.FiniteL2TimeTrace
import ChaplyginBlowup.TimeAnchoredBilinearJetRate
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! Every ordered word of the same forward solution has the actual
activation jet and the frozen normalized equation. Assemble those equations
in the Euclidean array without changing the generator or its source. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4600000 in
theorem finiteL2Trace_anchored_parameterJets
    {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) {S : Set D} (hS : UniqueDiffOn ℝ S)
    (A : D → Trace T (E →L[ℝ] E)) (a : D → E) (g W : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A S) (ha : ContDiffOn ℝ ∞ a S)
    (hg : ContDiffOn ℝ ∞ g S) (hW : ContDiffOn ℝ ∞ W S)
    (hInitial : ∀ y ∈ S, W y s = a y)
    (hRate : ∀ y ∈ S, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT (W y)) ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    {x : D} (hx : x ∈ S) (m : ℕ) (d : ι → D) :
    let v (w : Fin m → ι) := d ∘ w
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let wJet (w : Fin m → ι) := iteratedFDerivWithin ℝ m W S x (v w)
    let rJet (w : Fin m → ι) := iteratedFDerivWithin ℝ m R S x (v w)
    finiteL2Trace wJet s = WithLp.toLp 2 (fun w => iteratedFDerivWithin ℝ m a S x (v w)) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (finiteL2Trace wJet))
        (finiteL2Diagonal (Fin m → ι) (A x t) (finiteL2Trace wJet t)+finiteL2Trace rJet t)
        (Icc 0 T) (t:ℝ) := by
  intro v R wJet rJet
  let B := traceClmApply (E := E) (F := E) T
  have singleJet := closedTrace_iteratedFDerivWithin_of_anchored_bilinearRate
    (D := D) (E := E) (V := Trace T (E →L[ℝ] E)) hT s hS
  have physicalJet := singleJet B A a g W
  have anchoredJet := physicalJet hA ha hg hW hInitial hRate hx m
  refine ⟨?_,?_⟩
  · apply PiLp.ext
    intro i
    exact (anchoredJet (v i)).1
  · intro t
    apply finiteL2Trace_hasDerivWithinAt_forced hT (A x) wJet rJet t
    intro i
    have h := (anchoredJet (v i)).2 t
    change HasDerivWithinAt (traceExtension hT (wJet i))
      ((traceClmApply T (A x) (wJet i)+rJet i) t) (Icc 0 T) (t:ℝ) at h
    simpa only [ContinuousMap.add_apply,traceClmApply_apply] using h

end ChaplyginBlowup.TimeSobolev
