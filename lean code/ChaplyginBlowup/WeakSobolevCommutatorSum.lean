import ChaplyginBlowup.WeakSobolevCommutatorProduct
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Sum the actual lower-order Leibniz terms of the spatial flux
commutator with at least two derivatives on the coefficient. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup

open Acoustic Newtonian

/-- The ordered derivative pairs in the two sums of the differentiated
commutator. List multiplicity keeps repeated coordinate directions. -/
def lowerCommutatorWords {D : Type*} (i : D) (I : List D) : List (List D × List D) :=
  let p := derivativePartitions I
  ((p.filter (fun J => decide (2 ≤ J.1.length))).map (fun J => (J.1,i::J.2))) ++
    ((p.filter (fun J => decide (0 < J.1.length))).map (fun J => (i::J.1,J.2)))

theorem lowerCommutatorWords_orders {D : Type*} {i : D} {I : List D}
    {J : List D × List D} (h : J ∈ lowerCommutatorWords i I) :
    2 ≤ J.1.length ∧ J.1.length+J.2.length = I.length+1 := by
  simp only [lowerCommutatorWords,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq] at h
  rcases h with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · have hTotal := derivativePartitions_length ha.1
    simp only [List.length_cons]
    exact ⟨ha.2,by omega⟩
  · have hTotal := derivativePartitions_length ha.1
    simp only [List.length_cons]
    exact ⟨by omega,by omega⟩

theorem lowerCommutatorWords_length {D : Type*} (i : D) (I : List D) :
    (lowerCommutatorWords i I).length ≤ 2^(I.length+1) := by
  unfold lowerCommutatorWords
  simp only [List.length_append,List.length_map]
  calc
    _ ≤ (derivativePartitions I).length+(derivativePartitions I).length :=
      Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)
    _ = _ := by rw [derivativePartitions_card,pow_succ,Nat.mul_two]

theorem lpNorm_list_sum_le_of_uniform {D E : Type*} [NormedAddCommGroup E]
    (s : List D) (u : D → Space → E) (C : ℝ)
    (h : ∀ d ∈ s, MemLp (u d) 2 (volume : Measure Space) ∧ lpNorm (u d) 2 volume ≤ C) :
    let U := (s.map u).sum
    MemLp U 2 (volume : Measure Space) ∧ lpNorm U 2 volume ≤ (s.length:ℝ)*C := by
  induction s with
  | nil => simp
  | cons j s ih =>
    have h₀ := h j (List.mem_cons_self ..)
    obtain ⟨hS,hN⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine ⟨h₀.1.add hS,(lpNorm_add_le h₀.1 (by norm_num)).trans ?_⟩
    linarith only [h₀.2,hN]

variable {K L E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 7400000 in
theorem exists_lowerCommutatorWordSum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
        (U : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (a l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
      ∀ (I : List (Fin 3)) (i : Fin 3) (b : ℕ),
      let m := I.length
      5 ≤ b → b < m →
      (∀ l : List Space, l.length ≤ m+1 → (A l : Space → K) =ᵐ[volume] a l) →
      (∀ l : List Space, l.length < m+1 → ∀ e, IsSpatialWeakDerivative e (A l) (A (e::l))) →
      (∀ l : List Space, l.length < m-1 → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l))) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
      (∀ k ≤ m+1, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
      ∀ P : K →L[ℝ] L →L[ℝ] E,
      let R := ((lowerCommutatorWords i I).map (fun J x =>
        P (a (J.1.map axis) x) (U (J.2.map axis) x))).sum
      MemLp R 2 (volume : Measure Space) ∧
        lpNorm R 2 volume ≤ (2:ℝ)^(m+1)*(C*‖P‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hTerm⟩ := exists_commutator_spatialWord_productBound (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U ha hd I i b m hb hm hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀ hAlow hUlow hAhigh hUhigh P R
  let F (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (a (J.1.map axis) x) (U (J.2.map axis) x)
  let B := C*‖P‖*max (A₁*U₀) (A₀*U₁)
  have hF (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ lowerCommutatorWords i I) :
      MemLp (F J) 2 (volume : Measure Space) ∧ lpNorm (F J) 2 volume ≤ B := by
    obtain ⟨h₁,h₂⟩ := lowerCommutatorWords_orders hJ
    simpa only [F,B,List.ofFn_get] using
      hTerm a A U ha hd hb hm h₁ (show J.1.length+J.2.length = m+1 from h₂)
        hRep hA hU hA₀ hU₀ hAlow hUlow hAhigh hUhigh J.1.get J.2.get P
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (lowerCommutatorWords i I) F B hF
  have hA₁ : 0 ≤ A₁ := (spatialWordMaximum_nonneg A 0).trans (hAhigh 0 (Nat.zero_le _))
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC.le P.opNorm_nonneg) ((mul_nonneg hA₁ hU₀.le).trans (le_max_left ..))
  refine ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right ?_ hB)⟩
  exact_mod_cast lowerCommutatorWords_length i I

set_option maxHeartbeats 8500000 in
/-- The commutator with a coefficient multiplier uses only the previous
Sobolev order of the solution, including the terms with one coefficient
derivative. Each term uses one high norm at most. -/
theorem exists_multiplierCommutator_wordSum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
        (U : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (a l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
      ∀ (I : List (Fin 3)) (b : ℕ),
      let m := I.length
      4 ≤ b → b < m →
      (∀ l : List Space, l.length ≤ m → (A l : Space → K) =ᵐ[volume] a l) →
      (∀ l : List Space, l.length < m → ∀ e, IsSpatialWeakDerivative e (A l) (A (e::l))) →
      (∀ l : List Space, l.length < m-1 → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l))) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
      (∀ k ≤ m, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
      ∀ P : K →L[ℝ] L →L[ℝ] E,
      let H := ((commutatorPartitions I).map (fun J x =>
        P (a (J.1.map axis) x) (U (J.2.map axis) x))).sum
      MemLp H 2 (volume : Measure Space) ∧
        lpNorm H 2 volume ≤ (2:ℝ)^m*(C*‖P‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hTerm⟩ := exists_spatialWord_productBound_twoEndpoints (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U ha hd I b m hb hm hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀
    hAlow hUlow hAhigh hUhigh P H
  let F (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (a (J.1.map axis) x) (U (J.2.map axis) x)
  let B := C*‖P‖*max (A₁*U₀) (A₀*U₁)
  have hF (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ commutatorPartitions I) :
      MemLp (F J) 2 (volume : Measure Space) ∧ lpNorm (F J) 2 volume ≤ B := by
    have hsum : J.1.length+J.2.length = m :=
      derivativePartitions_length (List.mem_filter.mp hJ).1
    have hlt : J.2.length < m := commutatorPartitions_right_length hJ
    simpa only [F,B,List.ofFn_get] using hTerm a A U ha hd (mA := m) (mU := m-1)
      (by omega) (by omega) (by omega) (by omega : J.2.length ≤ m-1)
      (fun h : J.1.length+2 ≤ m-1 => by omega)
      (fun h : ¬J.1.length+2 ≤ m-1 => by omega)
      hRep hA hU hA₀ hU₀ hAlow hUlow hAhigh hUhigh J.1.get J.2.get P
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (commutatorPartitions I) F B hF
  have hA₁ : 0 ≤ A₁ := (spatialWordMaximum_nonneg A 0).trans (hAhigh 0 (Nat.zero_le _))
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC.le P.opNorm_nonneg) ((mul_nonneg hA₁ hU₀.le).trans (le_max_left ..))
  have hLen : (commutatorPartitions I).length ≤ 2^m := by
    rw [← derivativePartitions_card I]
    exact List.length_filter_le ..
  refine ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right ?_ hB)⟩
  exact_mod_cast hLen


set_option maxHeartbeats 8500000 in
/-- A product in the Bessel regular source may already contain a short
derivative word on the coefficient. At most two more total derivatives
of the operands than the available acoustic order are needed, even
when the initial coefficient word has length three. -/
theorem exists_shiftedProduct_spatialWordSum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
        (U : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (a l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
      ∀ (I S : List (Fin 3)) (b n mA : ℕ),
      5 ≤ b → b ≤ n → n ≤ mA → I.length ≤ n →
      I.length+S.length ≤ n+2 → I.length+S.length ≤ mA →
      (∀ l : List Space, l.length ≤ mA → (A l : Space → K) =ᵐ[volume] a l) →
      (∀ l : List Space, l.length < mA → ∀ e, IsSpatialWeakDerivative e (A l) (A (e::l))) →
      (∀ l : List Space, l.length < n → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l))) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
      (∀ k ≤ mA, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ n, spatialWordMaximum U k ≤ U₁) →
      ∀ P : K →L[ℝ] L →L[ℝ] E,
      let H := ((derivativePartitions I).map (fun J x =>
        P (a ((J.1 ++ S).map axis) x) (U (J.2.map axis) x))).sum
      MemLp H 2 (volume : Measure Space) ∧
        lpNorm H 2 volume ≤ (2:ℝ)^I.length*(C*‖P‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hTerm⟩ := exists_spatialWord_productBound_twoEndpoints (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U ha hd I S b n mA hb hbn hnA hI hIS hISA hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀
    hAlow hUlow hAhigh hUhigh P H
  let F (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (a ((J.1 ++ S).map axis) x) (U (J.2.map axis) x)
  let B := C*‖P‖*max (A₁*U₀) (A₀*U₁)
  have hF (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ derivativePartitions I) :
      MemLp (F J) 2 (volume : Measure Space) ∧ lpNorm (F J) 2 volume ≤ B := by
    have hsum := derivativePartitions_length hJ
    have hlen : (J.1 ++ S).length = J.1.length + S.length := List.length_append
    simpa only [F,B,List.ofFn_get] using hTerm a A U ha hd (mA := mA) (mU := n)
      hnA hbn (by omega : (J.1 ++ S).length ≤ mA) (by omega : J.2.length ≤ n)
      (fun h : (J.1 ++ S).length+2 ≤ n => by omega)
      (fun h : ¬(J.1 ++ S).length+2 ≤ n => by omega)
      hRep hA hU hA₀ hU₀ hAlow hUlow hAhigh hUhigh (J.1 ++ S).get J.2.get P
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) F B hF
  have hc : ((derivativePartitions I).length:ℝ) = (2:ℝ)^I.length := by
    exact_mod_cast derivativePartitions_card I
  rw [hc] at hNorm
  exact ⟨hMem,hNorm⟩

end ChaplyginBlowup
