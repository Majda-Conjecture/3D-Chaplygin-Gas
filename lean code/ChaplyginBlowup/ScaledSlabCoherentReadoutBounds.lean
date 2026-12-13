import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! All finite-order bounds for the same physical trace are bounds on
one correction in the base graph. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 5500000 in
theorem exists_coherentScaledSlabReadouts_of_baseTrace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q b : ℕ)
    (u : Trace T (HilbertSpatialL2 E)) (bound : ℕ → ℝ)
    (hLift : ∀ m, ∃ W : scaledSlabSobolevGraph E hT.le hf q (b+m),
      scaledSlabSobolevBaseTrace (E := E) hT.le hf q (b+m) W = u ∧ ‖W‖ ≤ bound m) :
    ∃ (w : scaledSlabSobolevGraph E hT.le hf q b)
      (W : ∀ m, scaledSlabSobolevGraph E hT.le hf q (b+m)),
      scaledSlabSobolevBaseTrace (E := E) hT.le hf q b w = u ∧
      (∀ m, scaledSlabSobolevBaseTrace (E := E) hT.le hf q (b+m) (W m) = u) ∧
      (∀ m, lowerScaledSlabSobolevGraph (E := E) hT.le hf q (Nat.le_add_right b m) (W m) = w) ∧
      ∀ m, ‖W m‖ ≤ bound m := by
  choose W hBase hBound using hLift
  let w : scaledSlabSobolevGraph E hT.le hf q b := W 0
  have hw : scaledSlabSobolevBaseTrace (E := E) hT.le hf q b w = u := hBase 0
  refine ⟨w,W,hw,hBase,?_,hBound⟩
  intro m
  apply scaledSlabSobolevBaseTrace_injective hT hf q b
  rw [scaledSlabSobolevBaseTrace_lower,hBase m,hw]

end ChaplyginBlowup.Acoustic
