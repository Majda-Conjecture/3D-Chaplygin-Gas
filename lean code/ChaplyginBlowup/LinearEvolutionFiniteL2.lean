import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel
import ChaplyginBlowup.FiniteL2Diagonal

/-! The propagator of an ordered Euclidean array is the same propagator
on every component, with no loss in its relative operator norm. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteL2Coefficient (ι : Type*) [Fintype ι] {T : ℝ} (B : Trace T (E →L[ℝ] E)) :
    Trace T (FiniteL2Array ι E →L[ℝ] FiniteL2Array ι E) :=
  ⟨fun t => finiteL2Diagonal ι (B t), (finiteL2DiagonalMap ι).continuous.comp B.continuous⟩

set_option maxHeartbeats 3000000 in
def onFiniteL2 (ι : Type*) [Fintype ι] {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}
    (U : Evolution T hT B) : Evolution T hT (finiteL2Coefficient ι B) := by
  let F := finiteL2Coefficient ι U.forward
  let G := finiteL2Coefficient ι U.backward
  refine ⟨F,G,?_,?_,?_⟩
  · intro t
    change (finiteL2Diagonal ι (U.forward t)).comp (finiteL2Diagonal ι (U.backward t)) = _
    rw [← finiteL2Diagonal_comp,U.forward_backward,finiteL2Diagonal_id]
  · intro t
    change (finiteL2Diagonal ι (U.backward t)).comp (finiteL2Diagonal ι (U.forward t)) = _
    rw [← finiteL2Diagonal_comp,U.backward_forward,finiteL2Diagonal_id]
  · intro t
    have hd := (finiteL2DiagonalMap (E := E) (F := E) ι).hasFDerivAt.comp_hasDerivWithinAt
      (t:ℝ) (U.derivative t)
    rw [finiteL2DiagonalMap_apply,finiteL2Diagonal_comp] at hd
    exact hd

theorem onFiniteL2_propagator (ι : Type*) [Fintype ι] {T : ℝ} {hT : 0 ≤ T}
    {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B) (s t : Icc (0:ℝ) T) :
    (U.onFiniteL2 ι).propagator t s = finiteL2Diagonal ι (U.propagator t s) :=
  (finiteL2Diagonal_comp ι (U.forward t) (U.backward s)).symm

theorem norm_onFiniteL2_propagator_le (ι : Type*) [Fintype ι] {T : ℝ} {hT : 0 ≤ T}
    {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B) (s t : Icc (0:ℝ) T) :
    ‖(U.onFiniteL2 ι).propagator t s‖ ≤ ‖U.propagator t s‖ := by
  rw [onFiniteL2_propagator]
  exact norm_finiteL2Diagonal_le ι _

end EulerLinearDuhamel.Evolution
