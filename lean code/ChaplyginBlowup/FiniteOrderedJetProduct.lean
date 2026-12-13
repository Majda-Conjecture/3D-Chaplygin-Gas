import ChaplyginBlowup.OrderedJetProduct

/-! The weak Leibniz rule on a finite spatial word family. Both operands
are evaluated at the actual subwords of the derivative partition. -/

noncomputable section

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K

def finiteOrderedJetProduct {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (U : List Space → L²) (l : List Space) (hl : l.length ≤ N) : L² :=
  ((derivativePartitions l).pmap
    (fun (p : List Space × List Space) (hp : p.1.length ≤ N) => A p.1 hp (U p.2))
    (fun p hp => by have h := derivativePartitions_length hp; omega)).sum

@[simp] theorem finiteOrderedJetProduct_nil {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (U : List Space → L²) :
    finiteOrderedJetProduct A U [] (Nat.zero_le N) = A [] (Nat.zero_le N) (U []) := by
  simp [finiteOrderedJetProduct,derivativePartitions]

/-- The Leibniz terms with at least one derivative on the coefficient.
The coefficient is only evaluated on words of length at most `N`. -/
def finiteOrderedJetCommutator {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (U : List Space → L²) (l : List Space) (hl : l.length ≤ N) : L² :=
  ((commutatorPartitions l).pmap
    (fun (p : List Space × List Space) (hp : p.1.length ≤ N) => A p.1 hp (U p.2))
    (fun _ hp => by
      have h := derivativePartitions_length (List.mem_filter.mp hp).1
      omega)).sum

private theorem sum_pmap_split {D E : Type*} [AddCommMonoid E] {P : D → Prop}
    (s : List D) (select : D → Bool) (f : ∀ d, P d → E) (hs : ∀ d ∈ s, P d) :
    (s.pmap f hs).sum =
      ((s.filter select).pmap f (fun d hd => hs d (List.mem_filter.mp hd).1)).sum +
      ((s.filter fun d => !select d).pmap f (fun d hd => hs d (List.mem_filter.mp hd).1)).sum := by
  induction s with
  | nil => simp
  | cons d s ih =>
    cases hd : select d
    · simp [hd, ih, add_assoc]
      ac_rfl
    · simp [hd, ih, add_assoc]

private theorem sum_pmap_singleton {D E : Type*} [AddMonoid E] {P : D → Prop}
    {s : List D} {d : D} (h : s = [d]) (f : ∀ x, P x → E) (hs : ∀ x ∈ s, P x) :
    (s.pmap f hs).sum = f d (hs d (h.symm ▸ List.mem_cons_self)) := by
  subst s
  simp

/-- Separate the undifferentiated principal operator from the true
commutator without extending the finite coefficient family. -/
theorem finiteOrderedJetProduct_eq_principal_add_commutator {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (U : List Space → L²) (l : List Space) (hl : l.length ≤ N) :
    finiteOrderedJetProduct A U l hl =
      A [] (Nat.zero_le N) (U l) + finiteOrderedJetCommutator A U l hl := by
  unfold finiteOrderedJetProduct
  rw [sum_pmap_split _ (fun p => p.1.isEmpty)]
  congr 1
  exact sum_pmap_singleton (derivativePartitions_empty_left l) _ _

/-- If the input is one spatial derivative of a smoothed field, a
commutator at order `m` uses only the field's words through order `m`. -/
theorem norm_finiteOrderedJetCommutator_le {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²)
    (U : List Space → L²) (l : List Space) (hl : l.length ≤ N) {C M : ℝ}
    (hC : 0 ≤ C) (hA : ∀ p ∈ commutatorPartitions l, ∀ hk, ‖A p.1 hk‖ ≤ C)
    (hU : ∀ p ∈ commutatorPartitions l, ‖U p.2‖ ≤ M) :
    ‖finiteOrderedJetCommutator A U l hl‖ ≤ (commutatorPartitions l).length * (C*M) := by
  let s := (commutatorPartitions l).attach
  let f (p : {p // p ∈ commutatorPartitions l}) := A p.val.1 (by
    have h := derivativePartitions_length (List.mem_filter.mp p.property).1
    omega) (U p.val.2)
  have hTerm (p : {p // p ∈ commutatorPartitions l}) : ‖f p‖ ≤ C*M :=
    ((A p.val.1 _).le_opNorm _).trans
      (mul_le_mul (hA p.val p.property _) (hU p.val p.property) (norm_nonneg _) hC)
  have hSum (q : List {p // p ∈ commutatorPartitions l}) :
      ‖(q.map f).sum‖ ≤ q.length * (C*M) := by
    induction q with
    | nil => simp
    | cons p q ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      exact (norm_add_le _ _).trans ((add_le_add (hTerm p) ih).trans_eq (add_comm _ _))
  simpa only [finiteOrderedJetCommutator,List.pmap_eq_map_attach,s,f,List.length_attach]
    using hSum s

set_option maxHeartbeats 4500000 in
/-- Differentiation of the finite product only consumes the coefficient
derivatives through the output order. -/
theorem finiteOrderedJetProduct_weakDerivative {N : ℕ}
    (A : ∀ l : List Space, l.length ≤ N → L² →L[ℝ] L²) (U : List Space → L²)
    (l : List Space) (hl : l.length < N) (e : Space)
    (hA : ∀ (j : List Space) (hj : j.length < N) {w z : L²},
      IsSpatialWeakDerivative e w z →
      IsSpatialWeakDerivative e (A j hj.le w)
        (A j hj.le z + A (e::j) (Nat.succ_le_of_lt hj) w))
    (hU : ∀ k : List Space, k.length < N → IsSpatialWeakDerivative e (U k) (U (e::k))) :
    IsSpatialWeakDerivative e (finiteOrderedJetProduct A U l hl.le)
      (finiteOrderedJetProduct A U (e::l) (Nat.succ_le_of_lt hl)) := by
  let Part := {p // p ∈ derivativePartitions l}
  let C (p : Part) : p.val.1.length < N := by
    have h := derivativePartitions_length p.property
    omega
  let P (p : Part) := A p.val.1 (C p).le (U p.val.2)
  let Q (p : Part) := A (e::p.val.1) (Nat.succ_le_of_lt (C p)) (U p.val.2)
  let R (p : Part) := A p.val.1 (C p).le (U (e::p.val.2))
  have hParts (p : Part) : IsSpatialWeakDerivative e (P p) (Q p+R p) := by
    rw [add_comm]
    apply hA p.val.1 (C p)
    apply hU
    have h := derivativePartitions_length p.property
    omega
  have hSum (s : List Part) :
      IsSpatialWeakDerivative e (s.map P).sum (s.map (fun p => Q p+R p)).sum := by
    induction s with
    | nil =>
      intro φ
      simp
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons] using (hParts p).add ih
  have hThis : finiteOrderedJetProduct A U l hl.le = ((derivativePartitions l).attach.map P).sum := by
    unfold finiteOrderedJetProduct
    rw [List.pmap_eq_map_attach]
  have hNext : finiteOrderedJetProduct A U (e::l) (Nat.succ_le_of_lt hl) =
      ((derivativePartitions l).attach.map (fun p => Q p+R p)).sum := by
    unfold finiteOrderedJetProduct
    simp only [List.pmap_eq_map_attach,derivativePartitions,List.attach_append,List.attach_map,
      List.map_append,List.map_map,List.sum_append,Function.comp_def]
    change ((derivativePartitions l).attach.map Q).sum + ((derivativePartitions l).attach.map R).sum = _
    rw [List.sum_map_add]
  rw [hThis,hNext]
  exact hSum (derivativePartitions l).attach

end ChaplyginBlowup
