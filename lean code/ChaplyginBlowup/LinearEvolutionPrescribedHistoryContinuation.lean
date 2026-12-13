import ChaplyginBlowup.LinearEvolutionHistoryAgreement
import ChaplyginBlowup.TimeTraceRestriction
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! Continue the same actual history from its terminal trace using the
full original source. Uniqueness identifies every historical time value. -/

noncomputable section

open Set
open scoped Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

set_option maxHeartbeats 7700000 in
theorem exists_forcedTrace_with_restrictedHistory (U : Evolution T hT B)
    (s : Icc (0:ℝ) T) (f : Trace T E) (hist : Trace (s:ℝ) E)
    (hHist : ∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 hist)
      ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) hist+restrictTrace s.property.2 f) t)
      (Icc 0 (s:ℝ)) (t:ℝ)) :
    let a := hist (rightEndpoint s.property.1)
    ∃ W : Trace T E, restrictTrace s.property.2 W = hist ∧ W s = a ∧
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W) (B t (W t)+f t) (Icc 0 T) (t:ℝ)) ∧
      ∀ t : Icc (0:ℝ) T, W t = U.propagator t s a +
        ∫ r in (s:ℝ)..(t:ℝ), U.forward t (U.transformedForcing f r) := by
  intro a
  obtain ⟨W,hW,hRate,hFormula⟩ := U.exists_solution_with_value_at f s a
  have hSub : Icc 0 (s:ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right s.property.2
  have hDer (t : ℝ) (ht : t ∈ Icc 0 (s:ℝ)) : HasDerivWithinAt (traceExtension hT W)
      (B (projIcc 0 T hT t) (traceExtension hT W t)+traceExtension hT f t) (Icc 0 (s:ℝ)) t := by
    simpa only [traceExtension, projIcc_of_mem hT (hSub ht)] using (hRate ⟨t,hSub ht⟩).mono hSub
  have hDerHist (t : ℝ) (ht : t ∈ Icc 0 (s:ℝ)) : HasDerivWithinAt (traceExtension s.property.1 hist)
      (B (projIcc 0 T hT t) (traceExtension s.property.1 hist t)+traceExtension hT f t) (Icc 0 (s:ℝ)) t := by
    simpa only [ContinuousMap.add_apply, traceClmApply_apply, restrictTrace_apply,
      traceExtension, projIcc_of_mem s.property.1 ht, projIcc_of_mem hT (hSub ht)] using hHist ⟨t,ht⟩
  have hs : (s:ℝ) ∈ Icc 0 (s:ℝ) := ⟨s.property.1,le_rfl⟩
  have hVal : traceExtension hT W s = traceExtension s.property.1 hist s := by
    change W s = hist ⟨s,hs⟩ at hW
    simpa only [traceExtension,projIcc_of_mem hT s.property,projIcc_of_mem s.property.1 hs,
      Subtype.eta] using hW
  have hEq := U.eqOn_of_forcedEquation_and_value hSub (convex_Icc 0 (s:ℝ))
    (traceExtension hT W) (traceExtension s.property.1 hist) (traceExtension hT f) hDer hDerHist hs hVal
  refine ⟨W,?_,hW,hRate,hFormula⟩
  apply ContinuousMap.ext
  intro t
  simpa only [restrictTrace_apply,traceExtension,projIcc_of_mem hT (hSub t.property),
    projIcc_of_mem s.property.1 t.property] using hEq t.property

set_option maxHeartbeats 5000000 in
theorem forcedTrace_eq_of_value (U : Evolution T hT B) (f W₁ W₂ : Trace T E)
    (s : Icc (0:ℝ) T) (hVal : W₁ s = W₂ s)
    (hRate₁ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₁)
      (B t (W₁ t)+f t) (Icc 0 T) (t:ℝ))
    (hRate₂ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₂)
      (B t (W₂ t)+f t) (Icc 0 T) (t:ℝ)) : W₁ = W₂ := by
  have hRate (W : Trace T E) (h : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W)
      (B t (W t)+f t) (Icc 0 T) (t:ℝ)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (traceExtension hT W)
        (B (projIcc 0 T hT t) (traceExtension hT W t)+traceExtension hT f t) (Icc 0 T) t := by
    simpa only [traceExtension,projIcc_of_mem hT ht] using h ⟨t,ht⟩
  have hs : traceExtension hT W₁ s = traceExtension hT W₂ s := by
    simpa only [traceExtension,projIcc_of_mem hT s.property,Subtype.eta] using hVal
  have hEq := U.eqOn_of_forcedEquation_and_value Subset.rfl (convex_Icc 0 T)
    (traceExtension hT W₁) (traceExtension hT W₂) (traceExtension hT f)
    (hRate W₁ hRate₁) (hRate W₂ hRate₂) s.property hs
  apply ContinuousMap.ext
  intro t
  simpa only [traceExtension,projIcc_of_mem hT t.property,Subtype.eta] using hEq t.property

end EulerLinearDuhamel.Evolution
