import ChaplyginBlowup.LongitudinalReciprocalWords
import ChaplyginBlowup.LongitudinalOrderedWordWeight

/-! The coefficient denominator is inverted only at a label where it is
bounded away from zero. All derivatives used below are subwords of the
word under consideration, so the finite number of time derivatives of
the given layer is respected. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

theorem subwords_of_derivative_partition {D : Type*} {w : List D} {p : List D × List D}
    (h : p ∈ derivativePartitions w) : p.1.Sublist w ∧ p.2.Sublist w := by
  induction w generalizing p with
  | nil =>
    obtain rfl : p = ([],[]) := by simpa [derivativePartitions] using h
    exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  | cons d w ih =>
    simp only [derivativePartitions,List.mem_append,List.mem_map] at h
    rcases h with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · exact ⟨(ih hq).1.cons_cons d,(ih hq).2.cons d⟩
    · exact ⟨(ih hq).1.cons d,(ih hq).2.cons_cons d⟩

private theorem fin_get_sum {D : Type*} (v : List D) (f : D → ℝ) :
    (∑ i : Fin v.length, f (v.get i)) = (v.map f).sum := by
  calc
    _ = ((List.ofFn v.get).map f).sum := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    _ = _ := by rw [List.ofFn_get]

set_option maxHeartbeats 2500000 in
theorem reciprocal_closed_word_bound {T r A H Q : ℝ} (ht : 0 < T)
    (hr : 0 ≤ r) (ha : 0 ≤ A) (hp : 0 ≤ H) (hq : 0 ≤ Q)
    (D : SpaceTime → ℝ) (l : List SpaceTime) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let R := (1+3*H*Q)*r
    ContDiffOn ℝ ∞ D S → ∀ z ∈ S, D z ≠ 0 → ‖(D z)⁻¹‖ ≤ H →
    (∀ w : List SpaceTime, w.Sublist l → w ≠ [] →
      ‖orderedDerivativeWithin S w D z‖ ≤ Q*weight w.length A r) →
    ‖orderedDerivativeWithin S l (fun y => (D y)⁻¹) z‖ ≤ H*weight l.length A R := by
  intro S R smooth z hz nonzero invBound dBound
  let M := 1+3*H*Q
  have mq : 0 ≤ 3*H*Q := mul_nonneg (mul_nonneg (by norm_num) hp) hq
  have m₁ : 1 ≤ M := le_add_of_nonneg_right mq
  have mr : 0 ≤ R := mul_nonneg (zero_le_one.trans m₁) hr
  have wp (j : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ weight j A ρ := by unfold weight; positivity
  have scale (j : ℕ) (hj : 0 < j) : (3*H*Q)*weight j A r ≤ weight j A R := by
    have h : 3*H*Q ≤ M^j := (le_add_of_nonneg_left zero_le_one).trans
      ((pow_one M).symm.le.trans (pow_le_pow_right₀ m₁ hj))
    have eq : weight j A R = M^j*weight j A r := by
      dsimp only [R,weight,M]
      rw [mul_pow]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right h (wp _ hr)
  let J (v : List SpaceTime) := orderedDerivativeWithin S v (fun y => (D y)⁻¹) z
  let K (v : List SpaceTime) := orderedDerivativeWithin S v D z
  let F (p : List SpaceTime × List SpaceTime) := K p.1*J p.2
  let G (p : List SpaceTime × List SpaceTime) := weight p.1.length A R*weight p.2.length A R
  have sumG (v : List SpaceTime) : (∑ i : Fin (commutatorPartitions v).length,
      G ((commutatorPartitions v).get i)) ≤ 3*weight v.length A R := by
    have total := ordered_partition_angle_weight_sum v 0 ha mr mr
    simp only [Nat.add_zero,max_self] at total
    change (∑ i : Fin (derivativePartitions v).length, G ((derivativePartitions v).get i)) ≤ _ at total
    rw [fin_get_sum,show ((derivativePartitions v).map G).sum =
      G ([],v)+((commutatorPartitions v).map G).sum from
      sum_derivativePartitions_principalTerm v (fun p q => G (p,q))] at total
    rw [fin_get_sum]
    exact (le_add_of_nonneg_left (mul_nonneg (wp _ mr) (wp _ mr))).trans total
  have go (n : ℕ) : ∀ v : List SpaceTime, v.length=n → v.Sublist l →
      ‖J v‖ ≤ H*weight v.length A R := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v len sub
      by_cases empty : v=[]
      · subst v
        simpa [J,orderedDerivativeWithin,weight] using invBound
      let parts := commutatorPartitions v
      have term (p : List SpaceTime × List SpaceTime) (mem : p ∈ parts) : H*‖F p‖ ≤ (H/3)*G p := by
        have both := subwords_of_derivative_partition (List.mem_filter.mp mem).1
        have short := commutatorPartitions_right_length mem
        have nl : p.1 ≠ [] := fun e => by
          have cond := (List.mem_filter.mp mem).2
          simp [e] at cond
        have lower := ih p.2.length (short.trans_eq len) p.2 rfl (both.2.trans sub)
        have upper := dBound p.1 (both.1.trans sub) nl
        have price := scale p.1.length (List.length_pos_iff.mpr nl)
        have h₁ : H*(Q*weight p.1.length A r) ≤ weight p.1.length A R/3 := by nlinarith only [price]
        change H*‖K p.1*J p.2‖ ≤ _
        rw [norm_mul,← mul_assoc]
        calc
          _ ≤ (weight p.1.length A R/3)*(H*weight p.2.length A R) :=
            mul_le_mul ((mul_le_mul_of_nonneg_left upper hp).trans h₁) lower (norm_nonneg _) (by positivity [wp p.1.length mr])
          _ = _ := by dsimp only [G]; ring
      have id := ordered_slab_reciprocal_lower_words ht D v empty smooth z hz nonzero
      change J v = -(D z)⁻¹*(parts.map F).sum at id
      rw [id,norm_mul,norm_neg,← fin_get_sum]
      calc
        _ ≤ H*(∑ i : Fin parts.length, ‖F (parts.get i)‖) :=
          mul_le_mul invBound (norm_sum_le _ _) (norm_nonneg _) hp
        _ = ∑ i : Fin parts.length, H*‖F (parts.get i)‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin parts.length, (H/3)*G (parts.get i) :=
          Finset.sum_le_sum (fun i _ => term _ (List.get_mem parts i))
        _ = (H/3)*∑ i : Fin parts.length, G (parts.get i) := (Finset.mul_sum _ _ _).symm
        _ ≤ (H/3)*(3*weight v.length A R) := mul_le_mul_of_nonneg_left (sumG v) (by positivity)
        _ = _ := by ring
  exact go l.length l rfl (List.Sublist.refl _)

end ChaplyginBlowup.Acoustic
