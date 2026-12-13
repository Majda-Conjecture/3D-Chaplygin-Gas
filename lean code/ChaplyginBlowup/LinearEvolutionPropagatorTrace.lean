import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel

/-! A column of the same two-time evolution is a closed homogeneous
trajectory with the prescribed value at its starting time. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

def propagatorTrace (U : Evolution T hT B) (s : Icc (0:ℝ) T) (z : E) : Trace T E :=
  ⟨fun t => U.propagator t s z,U.forward.continuous.clm_apply continuous_const⟩

theorem propagatorTrace_apply (U : Evolution T hT B) (s t : Icc (0:ℝ) T) (z : E) :
    U.propagatorTrace s z t = U.propagator t s z := rfl

set_option maxHeartbeats 1100000 in
theorem propagatorTrace_hasDerivWithinAt (U : Evolution T hT B) (s t : Icc (0:ℝ) T) (z : E) :
    HasDerivWithinAt (traceExtension hT (U.propagatorTrace s z))
      (B t (U.propagatorTrace s z t)) (Icc 0 T) (t:ℝ) := by
  let ev := ContinuousLinearMap.apply ℝ E (U.backward s z)
  exact ev.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (U.derivative t)

end EulerLinearDuhamel.Evolution
