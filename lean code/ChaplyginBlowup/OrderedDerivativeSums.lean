import ChaplyginBlowup.SpatialWeakCommutator

namespace ChaplyginBlowup

/-- The unique term with no derivative on the coefficient separates from the
remaining Leibniz terms. -/
theorem sum_derivativePartitions_principalTerm {D E : Type*} [AddCommMonoid E]
    (I : List D) (F : List D → List D → E) :
    ((derivativePartitions I).map (fun p => F p.1 p.2)).sum =
      F [] I+((commutatorPartitions I).map (fun p => F p.1 p.2)).sum := by
  let f (p : List D × List D) := F p.1 p.2
  have split (s : List (List D × List D)) : (s.map f).sum =
      ((s.filter (fun p => p.1.isEmpty)).map f).sum+
        ((s.filter (fun p => !p.1.isEmpty)).map f).sum := by
    induction s with
    | nil => simp
    | cons p s ih => cases hp : p.1.isEmpty <;> simp [hp,ih,add_assoc,add_left_comm]
  change ((derivativePartitions I).map f).sum = F [] I+((commutatorPartitions I).map f).sum
  rw [split,derivativePartitions_empty_left]
  simp only [f,commutatorPartitions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

end ChaplyginBlowup
