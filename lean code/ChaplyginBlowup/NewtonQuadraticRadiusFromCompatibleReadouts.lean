import ChaplyginBlowup.NewtonCarlemanOrderNorm
import ChaplyginBlowup.NewtonUniformScheduledQuadraticLoss

/-! A finite correction gauge selects compatible readouts. A tame lift
of its actual quadratic residual yields the second radius estimate. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

theorem exists_carlemanOrderNorm_diagonal_remainder_from_compatibleReadouts
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G →
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {X Y : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
        (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F),
      (∀ m, Function.Injective (P m)) → (∀ m, Function.Injective (Q m)) →
      ∀ (u : E) (f : F),
      (∀ U : ∀ m, X m, (∀ m, P m (U m) = u) →
        ∃ S : ∀ m, Y m, (∀ m, Q m (S m) = f) ∧
          ∀ m, ‖S m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
            (‖U (m+1)‖*‖U 0‖+‖U 0‖*‖U (m+1)‖)) →
      ∀ n : ℕ,
      carlemanOrderNorm (iterationRadius 1 (n+1)*G) freq Q f ≤
        ENNReal.ofReal (Real.exp (K*G*(radiusLoss n)⁻¹^15))*
          (carlemanOrderNorm ((iterationRadius 1 n+radiusLoss n)*G) freq P u)^2 := by
  obtain ⟨K,hK,hLoss⟩ := exists_carlemanNorm_diagonal_remainder_on_schedule hC
  refine ⟨K,hK,?_⟩
  intro G freq hG hf hLog E F _ _ _ _ X Y _ _ _ _ P Q hP hQ u f hRead n
  let s := (iterationRadius 1 n+radiusLoss n)*G
  by_cases hFinite : carlemanOrderNorm s freq P u = ⊤
  · change _ ≤ _ * (carlemanOrderNorm s freq P u)^2
    rw [hFinite,ENNReal.top_pow (by decide),ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))]
    exact le_top
  · obtain ⟨U,hU⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top (A := s)
      (zero_lt_one.trans_le hf) P u hFinite
    obtain ⟨S,hS,hCost⟩ := hRead U hU
    rw [carlemanOrderNorm_eq_of_readouts _ freq P hP u U hU,
      carlemanOrderNorm_eq_of_readouts _ freq Q hQ f S hS]
    refine hLoss hG hf hLog n (fun m => ENNReal.ofReal ‖U m‖) (fun m => ENNReal.ofReal ‖S m‖) ?_
    intro m
    have hm := ENNReal.ofReal_le_ofReal (hCost m)
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_mul (norm_nonneg _)] at hm
    exact hm

end ChaplyginBlowup.Newton
