import ChaplyginBlowup.TimeMeanZeroPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Taking a parameter derivative commutes with the closed historical
integral and retains the prescribed mean of that same parameter jet. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem totalTimeIntegral_traceToLp_iteratedFDerivWithin_eq
    {T : ℝ} (hT : 0 ≤ T) {S : Set D} (hS : UniqueDiffOn ℝ S)
    (W : D → Trace T E) (a : D → E)
    (hW : ContDiffOn ℝ ∞ W S) (ha : ContDiffOn ℝ ∞ a S)
    (hMean : ∀ y ∈ S, totalTimeIntegral hT (traceToLp hT (W y)) = T • a y)
    {x : D} (hx : x ∈ S) (m : ℕ) (v : Fin m → D) :
    totalTimeIntegral hT (traceToLp hT (iteratedFDerivWithin ℝ m W S x v)) =
      T • iteratedFDerivWithin ℝ m a S x v := by
  let L := (totalTimeIntegral (E := E) hT).comp (traceToLp hT)
  let C : E →L[ℝ] E := T • ContinuousLinearMap.id ℝ E
  have hEq : EqOn (L ∘ W) (C ∘ a) S := hMean
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hLeft := L.iteratedFDerivWithin_comp_left (hW x hx) hS hx hm
  have hRight := C.iteratedFDerivWithin_comp_left (ha x hx) hS hx hm
  have h := (hLeft.symm.trans (iteratedFDerivWithin_congr hEq hx m)).trans hRight
  exact congrArg (fun Q : D [×m]→L[ℝ] E => Q v) h

end ChaplyginBlowup.TimeSobolev
