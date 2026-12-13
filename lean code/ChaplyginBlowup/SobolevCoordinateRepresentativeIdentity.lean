import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity

/-! Each continuous coordinate word is the derivative of the same
smooth spatial representative of the original Sobolev trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6200000 in
theorem orderedDerivative_eq_sobolevCoordinateRepresentative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : List Space → HilbertSpatialL2 E)
    (hU : ∀ n, HasSpatialWeakDerivativesTo n U)
    (B : List Space → Space →ᵇ E)
    (hB : ∀ l, (U l : Space → E) =ᵐ[volume] (B l : Space → E)) :
    ∀ w : List (Fin 3), orderedDerivative (w.map axis) (B [] : Space → E) =
      (B (w.map axis) : Space → E) := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    let l := w.map axis
    change directional (axis i) (orderedDerivative l (B [] : Space → E)) = (B (axis i::l) : Space → E)
    rw [show orderedDerivative l (B [] : Space → E) = (B l : Space → E) from ih]
    funext x
    have hF := hasFDerivAt_finiteSobolev_boundedSpatialWord U (hU (l.length+3)) B
      (fun p _ => hB p) l le_rfl x
    rw [directional,hF.fderiv,sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply]
    change (∑ j : Fin 3, (axis i) j • B (axis j::l) x) = B (axis i::l) x
    rw [Finset.sum_eq_single i]
    · simp [axis]
    · intro j _ hj
      simp [axis,hj]
    · simp

end ChaplyginBlowup.Acoustic
