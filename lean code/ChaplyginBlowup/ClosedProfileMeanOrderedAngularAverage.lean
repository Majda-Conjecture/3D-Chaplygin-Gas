import ChaplyginBlowup.ClosedParameterIntegral
import ChaplyginBlowup.CylindricalJets

/-! Identify the actual mixed derivatives of the angular mean by keeping
every base derivative on the same closed slab and leaving the angle fixed. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Angle

universe u

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 7200000 in
theorem orderedDerivativeWithin_averageOf {S : Set X} (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E} (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)))
    (w : List X) :
    EqOn (orderedDerivativeWithin S w (fun x => averageOf P (fun θ => F (x,θ))))
      (fun x => averageOf P (fun θ => orderedDerivativeWithin (S ×ˢ (univ : Set ℝ))
        (w.map fun d => (d,0)) F (x,θ))) S := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons d w ih =>
    intro x hx
    let D := orderedDerivativeWithin (S ×ˢ (univ : Set ℝ)) (w.map fun e => (e,0)) F
    change fderivWithin ℝ (orderedDerivativeWithin S w (fun y => averageOf P (fun θ => F (y,θ)))) S x d =
      averageOf P (fun θ => fderivWithin ℝ D (S ×ˢ (univ : Set ℝ)) (x,θ) (d,0))
    rw [fderivWithin_congr' ih hx]
    exact averageOf_fderivWithin_apply hC hU hP
      (orderedDerivativeWithin_contDiffOn (hU.prod uniqueDiffOn_univ) hF _) hx d

end ChaplyginBlowup.Angle
