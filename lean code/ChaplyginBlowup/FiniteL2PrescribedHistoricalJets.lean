import ChaplyginBlowup.FiniteL2PrescribedHistoryBound
import ChaplyginBlowup.TimeTracePrescribedMeanJets
import ChaplyginBlowup.TimeAnchoredBilinearJetRate
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! The historical ordered jets of the same field keep the differentiated
prescribed mean and the exact frozen trace source. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 6400000 in
theorem norm_finiteL2Trace_historical_parameterJets_le_of_prescribedMean
    {T C K : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hK : 0 ≤ K) {S : Set D} (hS : UniqueDiffOn ℝ S)
    (A : D → Trace T (E →L[ℝ] E)) (g W : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A S) (hg : ContDiffOn ℝ ∞ g S) (hW : ContDiffOn ℝ ∞ W S) (ha : ContDiffOn ℝ ∞ a S)
    (hMean : ∀ y ∈ S, totalTimeIntegral hT.le (traceToLp hT.le (W y)) = T • a y)
    (hRate : ∀ y ∈ S, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le (W y)) ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    {x : D} (hx : x ∈ S)
    (hHistory : ∀ (u r : Trace T E) (b : E), totalTimeIntegral hT.le (traceToLp hT.le u) = T • b →
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le u)
        ((traceClmApply T (A x) u+r) t) (Icc 0 T) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp hT.le r‖)
    (m : ℕ) (d : ι → D) :
    let v (w : Fin m → ι) := d ∘ w
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let wJet (w : Fin m → ι) := iteratedFDerivWithin ℝ m W S x (v w)
    let aJet := WithLp.toLp 2 (fun w : Fin m → ι => iteratedFDerivWithin ℝ m a S x (v w))
    let rJet (w : Fin m → ι) := iteratedFDerivWithin ℝ m R S x (v w)
    ‖finiteL2Trace wJet‖ ≤ C*‖aJet‖+K*‖traceToLp hT.le (finiteL2Trace rJet)‖ := by
  intro v R wJet aJet rJet
  let B := traceClmApply (E := E) (F := E) T
  let s := leftEndpoint hT.le
  let L : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ s
  have hInitial : ContDiffOn ℝ ∞ (L ∘ W) S := L.contDiff.comp_contDiffOn hW
  have hPoint := closedTrace_iteratedFDerivWithin_of_anchored_bilinearRate
    (D := D) (E := E) (V := Trace T (E →L[ℝ] E)) hT.le s hS
  have hPhysical := hPoint B A (L ∘ W) g W
  have hJet := hPhysical hA hInitial hg hW (fun _ _ => rfl) hRate hx m
  apply norm_finiteL2Trace_le_of_component_prescribedMean_bound hT.le hC hK aJet wJet rJet
  intro w
  have hMeanJet := totalTimeIntegral_traceToLp_iteratedFDerivWithin_eq hT.le hS W a hW ha hMean hx m (v w)
  exact hHistory (wJet w) (rJet w) (aJet w) hMeanJet (hJet (v w)).2

end ChaplyginBlowup.TimeSobolev
