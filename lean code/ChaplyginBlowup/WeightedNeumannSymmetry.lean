import ChaplyginBlowup.WeightedNeumann

/-! Uniqueness of the actual Neumann fixed point transports any symmetry
of the base inverse and the weighted perturbation to the same solution. -/

noncomputable section

namespace ChaplyginBlowup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem weightedNeumannInverse_commute
    (G : Y →L[ℝ] X) (E : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (hL : ∀ f, L f = G (f+E (L f)) ∧ ∀ u, u = G (f+E u) → u = L f)
    (S : X →L[ℝ] X) (P : Y →L[ℝ] Y)
    (hG : ∀ f, S (G f) = G (P f)) (hE : ∀ u, P (E u) = E (S u)) :
    ∀ f, S (L f) = L (P f) := by
  intro f
  apply (hL (P f)).2
  calc
    S (L f) = S (G (f+E (L f))) := congrArg S (hL f).1
    _ = G (P (f+E (L f))) := hG _
    _ = G (P f+E (S (L f))) := by rw [map_add,hE]

end ChaplyginBlowup
