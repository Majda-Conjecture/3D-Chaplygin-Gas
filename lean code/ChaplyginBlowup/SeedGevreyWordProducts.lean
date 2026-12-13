import ChaplyginBlowup.OpenAIGeometry.WordConvolution
import ChaplyginBlowup.SoundJetFormula

/-! The sum of the actual Leibniz terms over all coordinate words has
the binomial convolution of the two complete word sums. This uses the
Pascal recurrence from OpenAI's Euler formalization, and works with
the existing list of Leibniz terms of the physical spatial weak jets. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

open OpenAIWord

variable {D : Type*} [Fintype D]

def coordinateWordSum (a : List D → ℝ) (n : ℕ) : ℝ :=
  ∑ I : Fin n → D, a (List.ofFn I)

theorem coordinateWordSum_succ (a : List D → ℝ) (n : ℕ) :
    coordinateWordSum a (n+1) = ∑ i, coordinateWordSum (fun I => a (i::I)) n := by
  calc
    coordinateWordSum a (n+1) =
        ∑ ji : D × (Fin n → D), a (List.ofFn (Fin.cons ji.1 ji.2)) :=
      ((Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [coordinateWordSum,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

theorem coordinateWordSum_snoc (a : List D → ℝ) (n : ℕ) :
    coordinateWordSum a (n+1) = ∑ i, coordinateWordSum (fun I => a (I++[i])) n := by
  calc
    coordinateWordSum a (n+1) =
        ∑ ji : D × (Fin n → D), a (List.ofFn (Fin.snoc ji.2 ji.1)) :=
      ((Fin.snocEquiv (fun _ : Fin (n+1) => D)).sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [coordinateWordSum,List.ofFn_succ_last,Fin.snoc_last,Fin.snoc_castSucc]

omit [Fintype D] in
/-- Separate the derivative choices in a fixed inner block from the
choices in the outer word. The order in each factor is preserved. -/
theorem sum_derivativePartitions_append {F : Type*} [AddMonoid F]
    (J I : List D) (f : List D × List D → F) :
    ((derivativePartitions (J++I)).map f).sum =
      ((derivativePartitions J).map (fun p =>
        ((derivativePartitions I).map (fun q => f (p.1++q.1,p.2++q.2))).sum)).sum := by
  induction J generalizing f with
  | nil => simp [derivativePartitions]
  | cons d J ih =>
    simp only [List.cons_append,derivativePartitions,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rw [ih (fun p => f (d::p.1,p.2)),ih (fun p => f (p.1,d::p.2))]

omit [Fintype D] in
private theorem sum_derivativePartitions_principal {F : Type*} [AddCommMonoid F]
    (I : List D) (f : List D × List D → F) :
    ((derivativePartitions I).map f).sum =
      f ([],I)+((commutatorPartitions I).map f).sum := by
  have split (s : List (List D × List D)) : (s.map f).sum =
      ((s.filter (fun p => p.1.isEmpty)).map f).sum+
        ((s.filter (fun p => !p.1.isEmpty)).map f).sum := by
    induction s with
    | nil => simp
    | cons p s ih => cases h : p.1.isEmpty <;> simp [h,ih,add_assoc,add_left_comm]
  rw [split,derivativePartitions_empty_left]
  simp [commutatorPartitions]

omit [Fintype D] in
/-- The commutator consists of the inner commutator and all products
with a nonempty coefficient derivative in the outer word. -/
theorem sum_commutatorPartitions_append {F : Type*} [AddCommMonoid F] [IsLeftCancelAdd F]
    (J I : List D) (f : List D × List D → F) :
    ((commutatorPartitions (J++I)).map f).sum =
      ((commutatorPartitions J).map (fun p => f (p.1,p.2++I))).sum+
        ((derivativePartitions J).map (fun p =>
          ((commutatorPartitions I).map (fun q => f (p.1++q.1,p.2++q.2))).sum)).sum := by
  have h := sum_derivativePartitions_append J I f
  simp_rw [sum_derivativePartitions_principal I,List.append_nil] at h
  rw [List.sum_map_add,sum_derivativePartitions_principal (J++I) f,
    sum_derivativePartitions_principal J (fun p => f (p.1,p.2++I))] at h
  simp only [add_assoc] at h
  exact add_left_cancel h

private def partitionProducts (a b : List D → ℝ) (I : List D) : ℝ :=
  ((derivativePartitions I).map (fun p => a p.1*b p.2)).sum

private theorem coordinateWordSum_partitionProducts (a b : List D → ℝ) (n : ℕ) :
    coordinateWordSum (partitionProducts a b) n =
      leibnizConvolution (coordinateWordSum a) (coordinateWordSum b) n := by
  induction n generalizing a b with
  | zero => simp [coordinateWordSum,partitionProducts,derivativePartitions,leibnizConvolution]
  | succ n ih =>
    rw [coordinateWordSum_succ,leibnizConvolution_succ]
    have h (i : D) : coordinateWordSum (fun I => partitionProducts a b (i::I)) n =
        leibnizConvolution (coordinateWordSum (fun I => a (i::I))) (coordinateWordSum b) n+
        leibnizConvolution (coordinateWordSum a) (coordinateWordSum (fun I => b (i::I))) n := by
      rw [← ih (fun I => a (i::I)) b,← ih a (fun I => b (i::I))]
      unfold coordinateWordSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro I _
      simp [partitionProducts,derivativePartitions,List.map_map,Function.comp_def]
    simp_rw [h]
    rw [Finset.sum_add_distrib,sum_convolution_left,sum_convolution_right]
    simp_rw [← coordinateWordSum_succ]
    exact add_comm _ _

omit [Fintype D] in
private theorem partitionProducts_zero_empty (a b : List D → ℝ) (I : List D) :
    ((commutatorPartitions I).map (fun p => a p.1*b p.2)).sum =
      partitionProducts (fun J => if J.isEmpty then 0 else a J) b I := by
  unfold commutatorPartitions partitionProducts
  generalize derivativePartitions I = s
  induction s with
  | nil => rfl
  | cons p s ih =>
    cases he : p.1 <;> simp [he,ih]

omit [Fintype D] in
private theorem norm_sum_map_le_products {E : Type*} [NormedAddCommGroup E]
    (a b : List D → ℝ) (F : List D → List D → E) (s : List (List D × List D))
    (h : ∀ p ∈ s, ‖F p.1 p.2‖ ≤ a p.1*b p.2) :
    ‖(s.map (fun p => F p.1 p.2)).sum‖ ≤ ((s.map (fun p => a p.1*b p.2)).sum) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans
      (add_le_add (h p (List.mem_cons_self ..))
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem commutator_coordinateWordSum_le {E : Type*} [NormedAddCommGroup E]
    (a b : List D → ℝ) (F : List D → List D → E) (n : ℕ)
    (h : ∀ p, p ≠ [] → ∀ q, ‖F p q‖ ≤ a p*b q) :
    (∑ I : Fin n → D, ‖((commutatorPartitions (List.ofFn I)).map
        (fun p => F p.1 p.2)).sum‖) ≤
      ∑ j ∈ range n, (n.choose (j+1):ℝ)*coordinateWordSum a (j+1)*
        coordinateWordSum b (n-(j+1)) := by
  let A (p : List D) := if p.isEmpty then 0 else a p
  have hTerm (I : Fin n → D) :
      ‖((commutatorPartitions (List.ofFn I)).map (fun p => F p.1 p.2)).sum‖ ≤
        partitionProducts A b (List.ofFn I) := by
    apply (norm_sum_map_le_products a b F _ ?_).trans_eq (partitionProducts_zero_empty a b _)
    intro p hp
    have hne : p.1 ≠ [] := by
      intro he
      simp [commutatorPartitions,he] at hp
    exact h p.1 hne p.2
  refine (Finset.sum_le_sum (fun I _ => hTerm I)).trans_eq ?_
  change coordinateWordSum (partitionProducts A b) n = _
  have hZero : coordinateWordSum A 0 = 0 := by simp [coordinateWordSum,A]
  have hPos (j : ℕ) : coordinateWordSum A (j+1) = coordinateWordSum a (j+1) := by
    unfold coordinateWordSum
    exact sum_congr rfl (by intro I _; simp [A,List.ofFn_succ])
  rw [coordinateWordSum_partitionProducts,leibnizConvolution,Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,hZero,zero_mul,add_zero,hPos]

theorem spatialWeakCommutator_coordinateWordSum_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K]
    (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) (n : ℕ) :
    let A (I : List (Fin 3)) := ‖B (I.map axis)‖
    let U (I : List (Fin 3)) := ‖u (I.map axis)‖
    (∑ I : Fin n → Fin 3, ‖spatialWeakCommutator B u ((List.ofFn I).map axis)‖) ≤
      ∑ j ∈ range n, (n.choose (j+1):ℝ)*coordinateWordSum A (j+1)*
        coordinateWordSum U (n-(j+1)) := by
  intro A U
  let F (p q : List (Fin 3)) := B (p.map axis) (u (q.map axis))
  have h := commutator_coordinateWordSum_le A U F n (fun p _ q => (B (p.map axis)).le_opNorm (u (q.map axis)))
  simpa only [spatialWeakCommutator,Acoustic.commutatorPartitions_map_eq,List.map_map,Function.comp_def,F] using h

end ChaplyginBlowup.Seed
