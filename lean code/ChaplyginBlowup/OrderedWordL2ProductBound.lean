import ChaplyginBlowup.OrderedWordSplits
import ChaplyginBlowup.FiniteL2BilinearReindex
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Group the positive-order coefficient terms by the number of selected
positions in each word. The Euclidean product bound costs exactly the
binomial count of those choices. -/

noncomputable section

open Finset ContinuousLinearMap
namespace ChaplyginBlowup

variable {ι E F G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The positive-order Leibniz terms, indexed by the selected positions. -/
def orderedWordCoefficientTerms (B : E →L[ℝ] F →L[ℝ] G)
    (a : (j : ℕ) → FiniteL2Array (Fin j → ι) E) (u : (j : ℕ) → FiniteL2Array (Fin j → ι) F)
    (m : ℕ) : FiniteL2Array (Fin m → ι) G :=
  ∑ j ∈ range m, ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1),
    WithLp.toLp 2 (fun w => B (a s.card (splitOrderedWord s ι w).1)
      (u (m-s.card) (splitOrderedWord s ι w).2))

set_option maxHeartbeats 2800000 in
theorem norm_orderedWordCoefficientTerms_le (B : E →L[ℝ] F →L[ℝ] G)
    (a : (j : ℕ) → FiniteL2Array (Fin j → ι) E) (u : (j : ℕ) → FiniteL2Array (Fin j → ι) F)
    (m : ℕ) : ‖orderedWordCoefficientTerms B a u m‖ ≤
      ∑ j ∈ range m, (m.choose (j+1):ℝ)*(‖B‖*‖a (j+1)‖*‖u (m-(j+1))‖) := by
  let P (s : Finset (Fin m)) : FiniteL2Array (Fin m → ι) G :=
    WithLp.toLp 2 (fun w => B (a s.card (splitOrderedWord s ι w).1) (u (m-s.card) (splitOrderedWord s ι w).2))
  change ‖∑ j ∈ range m, ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1), P s‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  calc
    _ ≤ ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1), ‖P s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ (univ : Finset (Fin m)).powersetCard (j+1),
        ‖B‖*‖a (j+1)‖*‖u (m-(j+1))‖ := by
      apply Finset.sum_le_sum
      intro s hs
      have hj := (Finset.mem_powersetCard.mp hs).2
      have hb : ‖P s‖ ≤ ‖B‖*‖a s.card‖*‖u (m-s.card)‖ :=
        norm_finiteL2_bilinear_reindex_le (splitOrderedWord s ι) B (a s.card) (u (m-s.card))
      rw [hj] at hb
      exact hb
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

end ChaplyginBlowup
