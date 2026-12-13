import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.OrderedDerivatives

/-! Ordered weak derivatives and the exact differentiated coefficient terms. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A family of actual weak spatial derivatives through a finite order. -/
def HasSpatialWeakDerivativesTo (n : ℕ) (u : List Space → HilbertSpatialL2 K) : Prop :=
  ∀ (l : List Space) (e : Space), l.length < n →
    IsSpatialWeakDerivative e (u l) (u (e :: l))

def commutatorPartitions {D : Type*} (l : List D) : List (List D × List D) :=
  (derivativePartitions l).filter (fun p => !p.1.isEmpty)

theorem commutatorPartitions_right_length {D : Type*} {l : List D} {p : List D × List D}
    (hp : p ∈ commutatorPartitions l) : p.2.length < l.length := by
  have hp' := List.mem_filter.mp hp
  have hLen := derivativePartitions_length hp'.1
  have hNonempty : 0 < p.1.length := by
    cases hp₁ : p.1 with
    | nil => simp [hp₁] at hp'
    | cons d ds => simp
  omega

/-- The part of Leibniz's rule with at least one derivative on the coefficient. -/
def spatialWeakCommutator (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) (l : List Space) : HilbertSpatialL2 K :=
  ((commutatorPartitions l).map fun p => B p.1 (u p.2)).sum

omit [CompleteSpace K] in
theorem spatialWeakCommutator_nil (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) : spatialWeakCommutator B u [] = 0 := rfl

omit [CompleteSpace K] in
theorem spatialWeakCommutator_congr (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    {u w : List Space → HilbertSpatialL2 K} (l : List Space)
    (he : ∀ j : List Space, j.length < l.length → u j = w j) :
    spatialWeakCommutator B u l = spatialWeakCommutator B w l := by
  unfold spatialWeakCommutator
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [he p.2 (commutatorPartitions_right_length hp)]

omit [CompleteSpace K] in
private theorem IsSpatialWeakDerivative.list_sum {D : Type*} (e : Space)
    (l : List D) (u w : D → HilbertSpatialL2 K)
    (h : ∀ p ∈ l, IsSpatialWeakDerivative e (u p) (w p)) :
    IsSpatialWeakDerivative e (l.map u).sum (l.map w).sum := by
  induction l with
  | nil =>
    intro φ
    simp
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h a List.mem_cons_self).add (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem splitDerivativePartitionSum {D E : Type*} [AddCommMonoid E]
    (l : List D) (b : D → Bool) (w : D → E) :
    (l.map w).sum = ((l.filter b).map w).sum + ((l.filter (fun i => !b i)).map w).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases h : b i <;> simp [h, ih, add_assoc, add_left_comm]

set_option maxHeartbeats 2000000 in
/-- Differentiating the commutator leaves only derivatives of the solution
already available through the current order. -/
theorem spatialWeakCommutator_has_derivative
    (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) (e : Space) (l : List Space)
    (h : ∀ p ∈ commutatorPartitions l,
      IsSpatialWeakDerivative e (B p.1 (u p.2)) (B (e :: p.1) (u p.2) + B p.1 (u (e :: p.2)))) :
    IsSpatialWeakDerivative e (spatialWeakCommutator B u l)
      (spatialWeakCommutator B u (e :: l) - B [e] (u l)) := by
  let L := commutatorPartitions l
  let P (p : List Space × List Space) := B (e :: p.1) (u p.2)
  let Q (p : List Space × List Space) := B p.1 (u (e :: p.2))
  have hSum : (L.map (fun p => P p + Q p)).sum = (L.map P).sum + (L.map Q).sum := by
    induction L with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  have hList : commutatorPartitions (e :: l) =
      (derivativePartitions l).map (fun p => (e :: p.1, p.2)) ++
        L.map (fun p => (p.1, e :: p.2)) := by
    simp [commutatorPartitions, derivativePartitions,List.filter_map,Function.comp_def,L]
  have hFull : ((derivativePartitions l).map P).sum = B [e] (u l) + (L.map P).sum := by
    rw [splitDerivativePartitionSum _ (fun p => p.1.isEmpty) P,derivativePartitions_empty_left]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,P,L,commutatorPartitions]
  have hJoin : spatialWeakCommutator B u (e :: l) - B [e] (u l) =
      (L.map (fun p => P p + Q p)).sum := by
    rw [spatialWeakCommutator,hList,List.map_append,List.sum_append,List.map_map,List.map_map]
    change ((derivativePartitions l).map P).sum + (L.map Q).sum - B [e] (u l) = _
    rw [hFull,hSum]
    abel
  rw [hJoin]
  exact IsSpatialWeakDerivative.list_sum e L _ _ h

end ChaplyginBlowup
