import ChaplyginBlowup.NewtonCarlemanOrderNorm

/-! The finite Carleman bound gives an actual compatible lift at each
order and controls its norm by the manuscript derivative weight. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]

theorem exists_orderReadouts_with_carleman_weight_bound {A freq M : ℝ}
    (hf : 0 < freq) (hM : 0 ≤ M)
    (P : ∀ m, H m →L[ℝ] E) (hP : ∀ m, Function.Injective (P m)) (x : E)
    (h : carlemanOrderNorm A freq P x ≤ ENNReal.ofReal M) :
    ∃ U : ∀ m, H m, (∀ m, P m (U m) = x) ∧
      ∀ m : ℕ, ‖U m‖ ≤ M*DerivativeWeight.weight m A freq := by
  have hFinite : carlemanOrderNorm A freq P x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨U,hU⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top hf P x hFinite
  refine ⟨U,hU,?_⟩
  intro m
  have hw : 0 ≤ DerivativeWeight.weight m A freq := by
    unfold DerivativeWeight.weight
    positivity
  have hAt := (le_carlemanNorm_mul_weight (A := A) hf (orderReadoutNorm P x) m).trans
    (mul_le_mul_left h (ENNReal.ofReal (DerivativeWeight.weight m A freq)))
  rw [orderReadoutNorm_eq_of_restrict P hP x m (U m) (hU m),← ENNReal.ofReal_mul hM] at hAt
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hw)).mp hAt

end ChaplyginBlowup.Newton
