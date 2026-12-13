import ChaplyginBlowup.OrderedCoefficientInverse
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SoundJetFormula

/-! Uniform bounds on Cartesian derivatives of the reciprocal of the true
positive sound speed, with constants independent of the spatial support. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5000000 in
theorem exists_soundReciprocal_coordinateBound (m : ℕ) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (c : Space → ℝ), ContDiff ℝ ∞ c → (∀ x, a ≤ c x) →
        (∀ l : List (Fin 3), l.length ≤ m → ∀ x, ‖orderedDerivative (l.map axis) c x‖ ≤ M) →
        ∀ l : List (Fin 3), l.length ≤ m → ∀ x,
          ‖orderedDerivative (l.map axis) (fun y => (c y)⁻¹) x‖ ≤ B := by
  have hZero (c : Space → ℝ) (hc : ∀ x, a ≤ c x) (x : Space) : ‖(c x)⁻¹‖ ≤ a⁻¹ := by
    have hPos := ha.trans_le (hc x)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
    exact (inv_le_inv₀ hPos ha).2 (hc x)
  induction m with
  | zero =>
    refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
    intro c hc hp hBound l hl x
    have he : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    exact hZero c hp x
  | succ m ih =>
    obtain ⟨B,hB,hOld⟩ := ih
    let E := a⁻¹*((2:ℝ)^(m+1)*(M*B))
    refine ⟨max B E,hB.trans_le (le_max_left _ _),?_⟩
    intro c hc hp hM' l hl x
    have hOld' := hOld c hc hp (fun j hj => hM' j (hj.trans (Nat.le_succ m)))
    by_cases hL : l.length ≤ m
    · exact (hOld' l hL x).trans (le_max_left _ _)
    have he : l.length = m+1 := by omega
    have hNe : l.map axis ≠ [] := by
      intro h
      have hh := congrArg List.length h
      simp only [List.length_map,List.length_nil,he] at hh
      omega
    let L := commutatorPartitions l
    let F (p : List (Fin 3) × List (Fin 3)) :=
      orderedDerivative (p.1.map axis) c x*
        orderedDerivative (p.2.map axis) (fun y => (c y)⁻¹) x
    have hAt (p : List (Fin 3) × List (Fin 3)) (hp' : p ∈ L) : ‖F p‖ ≤ M*B := by
      have hLen := derivativePartitions_length (List.mem_filter.mp hp').1
      have hRight := commutatorPartitions_right_length hp'
      rw [show ‖F p‖ = ‖orderedDerivative (p.1.map axis) c x‖ *
        ‖orderedDerivative (p.2.map axis) (fun y => (c y)⁻¹) x‖ from norm_mul _ _]
      exact mul_le_mul (hM' p.1 (by omega) x) (hOld' p.2 (by omega) x) (norm_nonneg _) hM
    have hList (W : List (List (Fin 3) × List (Fin 3))) (hW : ∀ p ∈ W, p ∈ L) :
        ‖(W.map F).sum‖ ≤ (W.length:ℝ)*(M*B) := by
      induction W with
      | nil => simp
      | cons p W ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
        calc
          _ ≤ ‖F p‖+‖(W.map F).sum‖ := norm_add_le _ _
          _ ≤ M*B+(W.length:ℝ)*(M*B) := add_le_add (hAt p (hW p (List.mem_cons_self ..)))
              (ih fun q hq => hW q (List.mem_cons_of_mem _ hq))
          _ = _ := by ring
    have hCard : (L.length:ℝ) ≤ (2:ℝ)^(m+1) := by
      have h := List.length_filter_le (l := derivativePartitions l)
        (fun p : List (Fin 3) × List (Fin 3) => !p.1.isEmpty)
      rw [derivativePartitions_card, he] at h
      change ((List.filter (fun p : List (Fin 3) × List (Fin 3) => !p.1.isEmpty)
        (derivativePartitions l)).length : ℝ) ≤ _
      exact_mod_cast h
    have hEq := orderedDerivative_inv_eq_lowerSum (l.map axis) hNe hc
      (fun y => (ha.trans_le (hp y)).ne') x
    simp only [commutatorPartitions_map_eq, List.map_map] at hEq
    change orderedDerivative (l.map axis) (fun y => (c y)⁻¹) x = -(c x)⁻¹*(L.map F).sum at hEq
    rw [hEq,norm_mul,norm_neg]
    refine (mul_le_mul (hZero c hp x) ((hList L (fun _ h => h)).trans
      (mul_le_mul_of_nonneg_right hCard (mul_nonneg hM hB.le))) (norm_nonneg _) (inv_nonneg.mpr ha.le)).trans ?_
    exact le_max_right B E

end ChaplyginBlowup.Acoustic
