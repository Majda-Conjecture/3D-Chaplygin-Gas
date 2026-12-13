import ChaplyginBlowup.OrderedDerivativeSums
import ChaplyginBlowup.OrderedJetProduct

/-! Counting and reindexing actual ordered Leibniz terms. -/

namespace ChaplyginBlowup

theorem derivativePartitions_card {D : Type*} (I : List D) :
    (derivativePartitions I).length = 2^I.length := by
  induction I with
  | nil => simp [derivativePartitions]
  | cons i I ih =>
    simp only [derivativePartitions,List.length_append,List.length_map,List.length_cons,ih,pow_succ]
    omega

theorem derivativePartitions_subset {D : Type*} {l : List D} {p : List D × List D}
    (hp : p ∈ derivativePartitions l) : p.1 ⊆ l ∧ p.2 ⊆ l := by
  induction l generalizing p with
  | nil =>
    have h : p = ([],[]) := by simpa [derivativePartitions] using hp
    subst p
    exact ⟨fun _ hx => hx,fun _ hx => hx⟩
  | cons d l ih =>
    simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · obtain ⟨h₁,h₂⟩ := ih hq
      exact ⟨fun _ hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => h₁ h)),
        fun _ hx => List.mem_cons_of_mem _ (h₂ hx)⟩
    · obtain ⟨h₁,h₂⟩ := ih hq
      exact ⟨fun _ hx => List.mem_cons_of_mem _ (h₁ hx),
        fun _ hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => h₂ h))⟩

theorem orderedDerivative_append_eq {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l k : List X) (f : X → E) :
    orderedDerivative (l++k) f = orderedDerivative l (orderedDerivative k f) := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append,orderedDerivative,ih]

theorem derivativePartitions_map {D E : Type*} (f : D → E) (l : List D) :
    derivativePartitions (l.map f) =
      (derivativePartitions l).map (fun p => (p.1.map f,p.2.map f)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.map_cons,derivativePartitions,ih,List.map_append,List.map_map,Function.comp_def]

theorem commutatorPartitions_map {D E : Type*} (f : D → E) (l : List D) :
    commutatorPartitions (l.map f) =
      (commutatorPartitions l).map (fun p => (p.1.map f,p.2.map f)) := by
  rw [commutatorPartitions,derivativePartitions_map,List.filter_map]
  simp only [Function.comp_def,List.isEmpty_map,commutatorPartitions]


/-- A fixed coefficient with bounded derivatives need not itself be
square integrable. Its actual ordered product still obeys the finite
Leibniz norm bound on the space of square-integrable fields. -/
theorem norm_orderedJetProduct_le_of_operatorBound {D K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (A : List D → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : List D → HilbertSpatialL2 K) (I : List D)
    {C M : ℝ} (hC : 0 ≤ C)
    (hA : ∀ J, J.length ≤ I.length → ‖A J‖ ≤ C)
    (hU : ∀ J, J.length ≤ I.length → ‖u J‖ ≤ M) :
    ‖orderedJetProduct A u I‖ ≤ (2:ℝ)^I.length*(C*M) := by
  let L := HilbertSpatialL2 K
  let F (p : List D × List D) : L := A p.1 (u p.2)
  have hSum (l : List L) (hl : ∀ x ∈ l, ‖x‖ ≤ C*M) :
      ‖l.sum‖ ≤ (l.length:ℝ)*(C*M) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := hl x List.mem_cons_self
      have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_add_le _ _).trans
        ((add_le_add hx ht).trans_eq (add_comm _ _))
  have he : ‖((derivativePartitions I).map F).sum‖ ≤
      (((derivativePartitions I).map F).length:ℝ)*(C*M) := by
    apply hSum
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hlen := derivativePartitions_length hp
    have hB := (A p.1).le_of_opNorm_le (hA p.1 (by omega)) (u p.2)
    exact hB.trans (mul_le_mul_of_nonneg_left (hU p.2 (by omega)) hC)
  simpa only [orderedJetProduct,F,List.length_map,derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] using he

end ChaplyginBlowup
