import ChaplyginBlowup.FiniteL2TimeTrace
import ChaplyginBlowup.TimeTraceOperatorComposition
import ChaplyginBlowup.OrderedWordJetWithin
import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! At each time the jets of the actual normalized forcing trace are the
ordered derivatives of the original pointwise frozen force. -/

noncomputable section

open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype ι] in
theorem finiteL2Trace_parameterJets_apply {T : ℝ} (t : Icc (0:ℝ) T)
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (d : ι → D) {u : D → Trace T E} (hu : ContDiffOn ℝ ∞ u O) (m : ℕ) :
    finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m u O x (d ∘ w)) t =
      orderedWordJet d (fun y => u y t) x m := by
  let L : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hSmooth : ContDiffOn ℝ ∞ (L ∘ u) O := L.contDiff.comp_contDiffOn hu
  apply PiLp.ext
  intro w
  change L (iteratedFDerivWithin ℝ m u O x (d ∘ w)) = orderedDerivative (List.ofFn (d ∘ w)) (L ∘ u) x
  have hMap := L.iteratedFDerivWithin_comp_left (hu x hx) hO.uniqueDiffOn hx hm
  calc
    _ = iteratedFDerivWithin ℝ m (L ∘ u) O x (d ∘ w) :=
      (congrArg (fun P : D [×m]→L[ℝ] E => P (d ∘ w)) hMap).symm
    _ = _ := iteratedFDerivWithin_apply_orderedWord hO hSmooth m (d ∘ w) hx

set_option maxHeartbeats 3600000 in
theorem norm_finiteL2Trace_frozen_forcing_le {T : ℝ} (t : Icc (0:ℝ) T)
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O) (d : ι → D)
    (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let Rm (w : Fin m → ι) := iteratedFDerivWithin ℝ m R O x (d ∘ w)
    ‖finiteL2Trace Rm t‖ ≤ ‖orderedWordJet d (fun y => g y t) x m‖ +
      ∑ j ∈ range m, (m.choose (j+1):ℝ)*
        (‖orderedWordJet d (fun y => A y t) x (j+1)‖ *
          ‖orderedWordJet d (fun y => W y t) x (m-(j+1))‖) := by
  intro R Rm
  let L : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  let M : Trace T (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousMap.evalCLM ℝ t
  have hDelta : ContDiffOn ℝ ∞ (fun y => A y-A x) O := hA.sub contDiffOn_const
  have hR : ContDiffOn ℝ ∞ R O := (contDiffOn_traceClmApply hDelta hW).add hg
  have hEq : (fun y => R y t) = fun y => (A y t-A x t) (W y t)+g y t := by
    funext y
    change (traceClmApply T (A y-A x) (W y)+g y) t = _
    rw [ContinuousMap.add_apply,traceClmApply_apply,ContinuousMap.sub_apply]
  change ‖finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m R O x (d ∘ w)) t‖ ≤ _
  rw [finiteL2Trace_parameterJets_apply t hO hx d hR m, hEq]
  exact norm_orderedWord_frozen_forcing_le hO hx d (M ∘ A) (L ∘ W) (L ∘ g)
    (M.contDiff.comp_contDiffOn hA) (L.contDiff.comp_contDiffOn hW) (L.contDiff.comp_contDiffOn hg) m

end ChaplyginBlowup.TimeSobolev
