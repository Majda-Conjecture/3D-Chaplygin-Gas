import ChaplyginBlowup.ScaledSlabSobolevCoherentRestrictions

/-! All retained time and spatial derivatives are identified by the
physical value, so each lowering map is injective. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4200000 in
theorem lowerScaledSlabSobolevGraph_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (lowerScaledSlabSobolevGraph (E := E) hT.le hf q hmn) := by
  intro U V h
  have ht (t : Icc (0:ℝ) T) :
      scaledSlabSobolevValue (K := E) hT.le hf q n t U =
        scaledSlabSobolevValue (K := E) hT.le hf q n t V :=
    (scaledSlabSobolevValue_lower hT.le hf q hmn U t).symm.trans
      ((congrArg (scaledSlabSobolevValue (K := E) hT.le hf q m t) h).trans
        (scaledSlabSobolevValue_lower hT.le hf q hmn V t))
  exact scaledSlabSobolevValue_injective hT hf q n U V ht

end ChaplyginBlowup.Acoustic
