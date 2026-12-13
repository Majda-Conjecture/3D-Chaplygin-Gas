import ChaplyginBlowup.SymmetricSlabGevreySolution

/-! The finite-radius coefficient bounds of the energy estimate also
give all the individual order bounds needed to construct its solution. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "H" => HilbertSpatialL2 K
local notation "Op" => (H →L[ℝ] H)

private theorem word_sum_le_of_gevrey_budget {r r₀ L : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (m : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (h : (∑ j ∈ range (m+1), seedGevreyWeight r j*a j) ≤ L) : a m ≤ L/seedGevreyWeight r₀ m := by
  apply (le_div_iff₀ (OpenAIWord.weight_pos hr₀ m)).mpr
  rw [mul_comm]
  have hW : seedGevreyWeight r₀ m ≤ seedGevreyWeight r m :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₀.le hr m) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hW (ha m)).trans
    ((single_le_sum (f := fun j => seedGevreyWeight r j*a j)
      (fun j _ => mul_nonneg (OpenAIWord.weight_pos (hr₀.trans_le hr) j).le (ha j))
      (mem_range.mpr (Nat.lt_succ_self m))).trans h)

set_option maxHeartbeats 7500000 in
theorem exists_forced_gevrey_solution {T r κ B₀ G M₀ : ℝ}
    (S : SymmetricSlabCoefficients T K) (hT : 0 ≤ T) (hr : 0 < r)
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hM₀ : 0 ≤ M₀)
    (A : ℝ → Fin 3 → List Space → Op) (B : ℝ → List Space → Op)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₁ : ∀ t, B t [] = S.lower t)
    (hAw : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {u w}, IsSpatialWeakDerivative e u w →
      IsSpatialWeakDerivative e (A t i j u) (A t i j w+A t i (e::j) u))
    (hBw : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {u w}, IsSpatialWeakDerivative e u w →
      IsSpatialWeakDerivative e (B t j u) (B t j w+B t (e::j) u))
    (F : List Space → ℝ → H) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hFw : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (F l t) (F (e::l) t))
    (x : List Space → H) (hx : ∀ l e, IsSpatialWeakDerivative e (x l) (x (e::l)))
    (hInit : ∀ N, seedWordPartial r N (fun l => x (l.map axis)) ≤ M₀) :
    let ρ (t : ℝ) := r*Real.exp (-κ*t)
    (∀ N t, t ∈ Icc 0 T →
      (∑ i, (ρ t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m*
        (if m=0 then 0 else coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m)) ≤ κ ∧
      seedWordPartial (ρ t) N (fun l => B t (l.map axis)) ≤ B₀ ∧
      seedWordPartial (ρ t) N (fun l => F (l.map axis) t) ≤ G) →
    ∃ V : List (Fin 3) → Trace T H,
      (∀ l, V l (leftEndpoint hT) = x (l.map axis)) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (V []))
        ((∑ i, S.principalOperator t i (V [i] t))+S.lower t (V [] t)+F [] t) (Icc 0 T) t) ∧
      ∀ N (t : Icc (0:ℝ) T), seedWordPartial (ρ t) N (fun l => V l t) ≤
        (M₀+G*(t:ℝ))*Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
  intro ρ hBudget
  let r₀ := ρ T
  have hpos (t : ℝ) : 0 < ρ t := mul_pos hr (Real.exp_pos _)
  have hLower (t : ℝ) (ht : t ∈ Icc 0 T) : r₀ ≤ ρ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hκ))) hr.le
  have hUpper (t : ℝ) (ht : t ∈ Icc 0 T) : ρ t ≤ r :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hκ) ht.1)) hr.le).trans_eq (mul_one _)
  let w := seedGevreyWeight r₀
  let a (i : Fin 3) (m : ℕ) := if m=0 then max 0 (S.principalBound i) else r*κ/w m
  let b (m : ℕ) := B₀/w m
  let f (m : ℕ) := G/w m
  have hw (m : ℕ) : 0 < w m := OpenAIWord.weight_pos (hpos T) m
  have hAnn (i : Fin 3) (m : ℕ) : 0 ≤ a i m := by
    unfold a
    split_ifs
    · exact le_max_left ..
    · exact div_nonneg (mul_nonneg hr.le hκ) (hw m).le
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 3) (m : ℕ) :
      coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m ≤ a i m := by
    let v (j : ℕ) := if j=0 then 0 else coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) j
    have hv (j : ℕ) : 0 ≤ v j := by
      unfold v
      split_ifs
      · exact le_rfl
      · exact sum_nonneg fun I _ => norm_nonneg (A t i ((List.ofFn I).map axis))
    by_cases hm : m=0
    · subst m
      have he : coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) 0 = ‖A t i []‖ := by
        simp [coordinateWordSum]
      rw [he,hA₀,show a i 0 = max 0 (S.principalBound i) from rfl]
      exact (S.principalNorm t ht i).trans (le_max_right _ _)
    · have hOne : (ρ t)⁻¹*(∑ j ∈ range (m+1), seedGevreyWeight (ρ t) j*v j) ≤ κ := by
        apply le_trans _ (hBudget m t ht).1
        apply single_le_sum (f := fun k : Fin 3 => (ρ t)⁻¹ * ∑ j ∈ range (m+1),
          seedGevreyWeight (ρ t) j*(if j=0 then 0 else coordinateWordSum
            (fun l : List (Fin 3) => ‖A t k (l.map axis)‖) j)) _ (mem_univ i)
        intro k _
        apply mul_nonneg (inv_nonneg.mpr (hpos t).le)
        apply sum_nonneg
        intro j _
        apply mul_nonneg (OpenAIWord.weight_pos (hpos t) j).le
        split_ifs
        · exact le_rfl
        · exact sum_nonneg fun I _ => norm_nonneg (A t k ((List.ofFn I).map axis))
      have hSum : (∑ j ∈ range (m+1), seedGevreyWeight (ρ t) j*v j) ≤ r*κ := by
        have hh := mul_le_mul_of_nonneg_left hOne (hpos t).le
        rw [← mul_assoc,mul_inv_cancel₀ (hpos t).ne',one_mul] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (hUpper t ht) hκ)
      simpa only [v,if_neg hm,a,w] using
        word_sum_le_of_gevrey_budget (hpos T) (hLower t ht) m v hv hSum
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℕ) :
      coordinateWordSum (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m ≤ b m :=
    word_sum_le_of_gevrey_budget (hpos T) (hLower t ht) m _
      (fun _ => sum_nonneg fun I _ => norm_nonneg (B t ((List.ofFn I).map axis))) (hBudget m t ht).2.1
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℕ) :
      coordinateWordSum (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m ≤ f m :=
    word_sum_le_of_gevrey_budget (hpos T) (hLower t ht) m _
      (fun _ => sum_nonneg fun I _ => norm_nonneg (F ((List.ofFn I).map axis) t)) (hBudget m t ht).2.2
  obtain ⟨V,hV₀,hVw,hVt,hV⟩ := exists_symmetricSlab_gevreySolution hT hr hκ hB₀ S A B hA₀ hB₁ hAw hBw
    F hFc hFw x hx a b f hAnn (fun m => div_nonneg hB₀ (hw m).le) (fun m => div_nonneg hG (hw m).le)
    hA hB hF (fun _ => G) continuous_const (fun _ _ => hG) (fun t ht N => hBudget N t ht)
  refine ⟨V,hV₀,hVw,hVt,?_⟩
  intro N t
  refine (hV t N).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (t:ℝ) G]
  exact mul_le_mul_of_nonneg_right (add_le_add (hInit N) le_rfl) (Real.exp_nonneg _)

end ChaplyginBlowup.SymmetricSlabCoefficients
