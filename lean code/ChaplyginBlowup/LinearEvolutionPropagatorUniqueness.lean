import ChaplyginBlowup.LinearEvolutionHistoryAgreement

/-! The two-time propagator is fixed by the original generator and the
identity at the source time. Thus the geometric computation and the
selected physical continuation have the same propagator. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 6200000 in
theorem propagator_eq_of_generator_eq {B B' : Trace T (E →L[ℝ] E)}
    (U : Evolution T hT B) (U' : Evolution T hT B') (hB : B = B')
    (s t : Icc (0:ℝ) T) : U.propagator t s = U'.propagator t s := by
  subst B'
  apply ContinuousLinearMap.ext
  intro a
  let p (V : Evolution T hT B) (r : ℝ) := (traceExtension hT V.forward r) (V.backward s a)
  have hValue (V : Evolution T hT B) : p V s = a := by
    change V.forward (projIcc 0 T hT s) (V.backward s a) = a
    rw [projIcc_of_mem hT s.property]
    exact congrArg (fun M : E →L[ℝ] E => M a) (V.forward_backward s)
  have hD (V : Evolution T hT B) (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt (p V) (B (projIcc 0 T hT r) (p V r)+(fun _ : ℝ => (0:E)) r) (Icc 0 T) r := by
    let e : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (V.backward s a)
    have he := e.hasFDerivAt.comp_hasDerivWithinAt r (V.derivative ⟨r,hr⟩)
    change HasDerivWithinAt (p V) (B (projIcc 0 T hT r)
      (V.forward (projIcc 0 T hT r) (V.backward s a))+0) (Icc 0 T) r
    rw [projIcc_of_mem hT hr, add_zero]
    exact he
  have h := U.eqOn_of_forcedEquation_and_value Subset.rfl (convex_Icc 0 T)
    (p U) (p U') (fun _ => 0) (hD U) (hD U') s.property ((hValue U).trans (hValue U').symm)
  have ht := h t.property
  change U.forward (projIcc 0 T hT t) (U.backward s a) = U'.forward (projIcc 0 T hT t) (U'.backward s a) at ht
  rw [projIcc_of_mem hT t.property] at ht
  exact ht

end EulerLinearDuhamel.Evolution
