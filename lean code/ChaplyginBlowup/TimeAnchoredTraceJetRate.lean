import ChaplyginBlowup.TimePrimitiveAt
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Parameter jets of a closed path preserve the prescribed activation
value and differentiate the actual closed time rate at the same order. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3200000 in
theorem closedTrace_iteratedFDerivWithin_of_anchoredRate
    {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) {S : Set D} (hS : UniqueDiffOn ℝ S)
    (a : D → E) (W R : D → Trace T E) (ha : ContDiffOn ℝ ∞ a S) (hR : ContDiffOn ℝ ∞ R S)
    (hInitial : ∀ y ∈ S, W y s = a y)
    (hRate : ∀ y ∈ S, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT (W y)) (R y t) (Icc 0 T) (t:ℝ)) :
    ContDiffOn ℝ ∞ W S ∧
      ∀ x ∈ S, ∀ (m : ℕ) (v : Fin m → D),
        let Wm := iteratedFDerivWithin ℝ m W S x v
        let Rm := iteratedFDerivWithin ℝ m R S x v
        Wm s = iteratedFDerivWithin ℝ m a S x v ∧
          ∀ t : Icc (0:ℝ) T,
            HasDerivWithinAt (traceExtension hT Wm) (Rm t) (Icc 0 T) (t:ℝ) := by
  let C : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  let P := (primitiveTraceAt (E := E) hT s).comp (traceToLp hT)
  have h₀ : ContDiffOn ℝ ∞ (C ∘ a) S := C.contDiff.comp_contDiffOn ha
  have h₁ : ContDiffOn ℝ ∞ (P ∘ R) S := P.contDiff.comp_contDiffOn hR
  have he : EqOn W ((C ∘ a)+(P ∘ R)) S := by
    intro y hy
    have h := trace_eq_const_add_primitiveAt_of_rate hT s (W y) (R y) (hRate y hy)
    rw [hInitial y hy] at h
    exact h
  refine ⟨(h₀.add h₁).congr he,?_⟩
  intro x hx m v Wm Rm
  let am := iteratedFDerivWithin ℝ m a S x v
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hJet : Wm = C am+P Rm := by
    change iteratedFDerivWithin ℝ m W S x v = _
    rw [iteratedFDerivWithin_congr he hx m,
      iteratedFDerivWithin_add_apply ((h₀ x hx).of_le hm) ((h₁ x hx).of_le hm) hS hx,
      C.iteratedFDerivWithin_comp_left (ha x hx) hS hx hm,
      P.iteratedFDerivWithin_comp_left (hR x hx) hS hx hm]
    rfl
  constructor
  · rw [hJet]
    change am + primitiveTraceAt hT s (traceToLp hT Rm) s = am
    rw [primitiveTraceAt_at_anchor,add_zero]
  · intro t
    rw [hJet]
    exact (hasDerivWithinAt_primitiveTraceAt_of_continuousTrace hT s t Rm).const_add am

end ChaplyginBlowup.TimeSobolev
