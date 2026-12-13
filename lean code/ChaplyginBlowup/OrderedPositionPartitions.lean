import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.OrderedWordSplits
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The manuscript's list partition expansion is the sum over subsets of
positions. Count two occurrences of the same direction as two positions. -/

noncomputable section

open Finset
namespace ChaplyginBlowup

private def maskWord {m : ℕ} {D : Type*} (mask : Fin m → Bool) (w : Fin m → D) : List D :=
  ((List.finRange m).filter mask).map w

private theorem maskWord_cons {m : ℕ} {D : Type*} (b : Bool) (mask : Fin m → Bool)
    (w : Fin (m+1) → D) :
    maskWord (Fin.cons b mask) w = if b then w 0 :: maskWord mask (Fin.tail w) else maskWord mask (Fin.tail w) := by
  cases b <;> simp [maskWord,List.finRange_succ,List.filter_map,List.map_map,Function.comp_def,Fin.tail]

private theorem maskWord_not_cons {m : ℕ} {D : Type*} (b : Bool) (mask : Fin m → Bool)
    (w : Fin (m+1) → D) :
    maskWord (fun i => !((Fin.cons b mask : Fin (m+1) → Bool) i)) w =
      if b then maskWord (fun i => !mask i) (Fin.tail w) else w 0 :: maskWord (fun i => !mask i) (Fin.tail w) := by
  have h : (fun i => !((Fin.cons b mask : Fin (m+1) → Bool) i)) = Fin.cons (!b) (fun i => !mask i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [h,maskWord_cons]
  cases b <;> rfl

private theorem derivativePartitions_sum_masks {m : ℕ} {D H : Type*} [AddCommMonoid H]
    (w : Fin m → D) (f : List D × List D → H) :
    ((derivativePartitions (List.ofFn w)).map f).sum =
      ∑ b : Fin m → Bool, f (maskWord b w,maskWord (fun i => !b i) w) := by
  induction m generalizing f with
  | zero => simp [derivativePartitions,maskWord]
  | succ m ih =>
    rw [List.ofFn_succ,derivativePartitions,List.map_append,List.map_map,List.map_map,List.sum_append]
    change ((derivativePartitions (List.ofFn (Fin.tail w))).map (fun p => f (w 0 :: p.1,p.2))).sum +
      ((derivativePartitions (List.ofFn (Fin.tail w))).map (fun p => f (p.1,w 0 :: p.2))).sum = _
    rw [ih,ih]
    calc
      _ = ∑ p : Bool × (Fin m → Bool),
          f (maskWord (Fin.cons p.1 p.2) w,
            maskWord (fun i => !((Fin.cons p.1 p.2 : Fin (m+1) → Bool) i)) w) := by
        rw [Fintype.sum_prod_type]
        simp [maskWord_cons,maskWord_not_cons,add_comm]
      _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Bool)) _ _ (fun _ => rfl)

private def maskPositions (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun b := univ.filter fun i => b i
  invFun s i := decide (i ∈ s)
  left_inv b := by
    funext i
    cases h : b i <;> simp [h]
  right_inv s := by
    ext i
    simp

private theorem sort_maskPositions {m : ℕ} (b : Fin m → Bool) :
    (maskPositions m b).sort = (List.finRange m).filter b := by
  have h : ((List.finRange m).filter b).SortedLT := ((List.sortedLT_finRange m).pairwise.filter b).sortedLT
  apply ((maskPositions m b).sortedLT_sort).eq_of_mem_iff h
  intro i
  simp [maskPositions]

private theorem maskPositions_not {m : ℕ} (b : Fin m → Bool) :
    maskPositions m (fun i => !b i) = (maskPositions m b)ᶜ := by
  ext i
  simp [maskPositions]

theorem derivativePartitions_sum_positions {m : ℕ} {D H : Type*} [AddCommMonoid H]
    (w : Fin m → D) (f : List D × List D → H) :
    ((derivativePartitions (List.ofFn w)).map f).sum =
      ∑ s : Finset (Fin m), f (s.sort.map w,((sᶜ).sort).map w) := by
  rw [derivativePartitions_sum_masks]
  apply Fintype.sum_equiv (maskPositions m)
  intro b
  rw [sort_maskPositions,← maskPositions_not,sort_maskPositions]
  rfl

private theorem sum_filter_left_nonempty {D H : Type*} [AddCommMonoid H]
    (l : List (List D × List D)) (f : List D × List D → H) :
    ((l.filter fun p => !p.1.isEmpty).map f).sum =
      (l.map (fun p => if p.1.isEmpty then 0 else f p)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    cases a <;> simp [ih]

theorem derivativePartitions_positive_sum_positions {m : ℕ} {D H : Type*} [AddCommMonoid H]
    (w : Fin m → D) (f : List D × List D → H) :
    (((derivativePartitions (List.ofFn w)).filter fun p => !p.1.isEmpty).map f).sum =
      ∑ j ∈ range m, ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1),
        f (s.sort.map w,((sᶜ).sort).map w) := by
  let term (s : Finset (Fin m)) := if (s.sort.map w).isEmpty then 0 else f (s.sort.map w,((sᶜ).sort).map w)
  rw [sum_filter_left_nonempty,derivativePartitions_sum_positions]
  change (∑ s : Finset (Fin m), term s) = _
  rw [← Finset.powerset_univ,Finset.sum_powerset,card_univ,Fintype.card_fin,sum_range_succ']
  have hZero : (∑ s ∈ (univ : Finset (Fin m)).powersetCard 0, term s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have h := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hs).2
    subst s
    simp [term]
  rw [hZero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  cases he : s.sort.map w with
  | nil =>
    have h := congrArg List.length he
    simp only [List.length_map,Finset.length_sort,List.length_nil] at h
    exact (Nat.succ_ne_zero j (hcard.symm.trans h)).elim
  | cons a l =>
    change (if (s.sort.map w).isEmpty then 0 else f (s.sort.map w, (sᶜ).sort.map w)) = _
    rw [he]
    rfl

private theorem ofFn_sorted_positions {m j : ℕ} {D : Type*} (s : Finset (Fin m))
    (hs : s.card = j) (w : Fin m → D) :
    List.ofFn (fun k => w (s.orderEmbOfFin hs k)) = s.sort.map w := by
  apply List.ext_getElem
  · simp [hs]
  · intro k hk₁ hk₂
    simp [Finset.orderEmbOfFin_apply]

theorem ofFn_splitOrderedWord_fst {m : ℕ} {D : Type*} (s : Finset (Fin m)) (w : Fin m → D) :
    List.ofFn (splitOrderedWord s D w).1 = s.sort.map w :=
  ofFn_sorted_positions s rfl w

theorem ofFn_splitOrderedWord_snd {m : ℕ} {D : Type*} (s : Finset (Fin m)) (w : Fin m → D) :
    List.ofFn (splitOrderedWord s D w).2 = (sᶜ).sort.map w :=
  ofFn_sorted_positions (sᶜ) (orderedWord_compl_card s) w

end ChaplyginBlowup
