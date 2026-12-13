import ChaplyginBlowup.ScaledSlabSobolevInclusion

/-! The same physical slices determine the coherent order restrictions
used to identify the common Newton limit. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Keep every retained spatial and time derivative of the same field. -/
def lowerScaledSlabSobolevGraph {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    scaledSlabSobolevGraph E hT hf q n →L[ℝ] scaledSlabSobolevGraph E hT hf q m :=
  Classical.choose (exists_lowerScaledSlabSobolevGraph (E := E) hT hf q hmn)

theorem norm_lowerScaledSlabSobolevGraph_le {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) (U : scaledSlabSobolevGraph E hT hf q n) :
    ‖lowerScaledSlabSobolevGraph (E := E) hT hf q hmn U‖ ≤ ‖U‖ :=
  (Classical.choose_spec (exists_lowerScaledSlabSobolevGraph (E := E) hT hf q hmn)).1 U

theorem scaledSlabSobolevValue_lower {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) (U : scaledSlabSobolevGraph E hT hf q n) (t : Icc (0:ℝ) T) :
    scaledSlabSobolevValue (K := E) hT hf q m t (lowerScaledSlabSobolevGraph (E := E) hT hf q hmn U) =
      scaledSlabSobolevValue (K := E) hT hf q n t U :=
  (Classical.choose_spec (exists_lowerScaledSlabSobolevGraph (E := E) hT hf q hmn)).2 U t

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 3000000 in
theorem lowerScaledSlabSobolevGraph_trans {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (q : ℕ) {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p)
    (U : scaledSlabSobolevGraph E hT.le hf q p) :
    lowerScaledSlabSobolevGraph (E := E) hT.le hf q hmn (lowerScaledSlabSobolevGraph (E := E) hT.le hf q hnp U) =
      lowerScaledSlabSobolevGraph (E := E) hT.le hf q (hmn.trans hnp) U := by
  have h (t : Icc (0:ℝ) T) :
      scaledSlabSobolevValue (K := E) hT.le hf q m t
        (lowerScaledSlabSobolevGraph (E := E) hT.le hf q hmn (lowerScaledSlabSobolevGraph (E := E) hT.le hf q hnp U)) =
      scaledSlabSobolevValue (K := E) hT.le hf q m t
        (lowerScaledSlabSobolevGraph (E := E) hT.le hf q (hmn.trans hnp) U) :=
    ((scaledSlabSobolevValue_lower hT.le hf q hmn _ t).trans
      (scaledSlabSobolevValue_lower hT.le hf q hnp U t)).trans
      (scaledSlabSobolevValue_lower hT.le hf q (hmn.trans hnp) U t).symm
  exact scaledSlabSobolevValue_injective hT hf q m _ _ h

end ChaplyginBlowup.Acoustic
