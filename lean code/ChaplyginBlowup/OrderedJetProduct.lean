import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.OrderedDerivativeSums

/-! The ordered Leibniz sum, indexed by the actual coordinate directions
and using the same derivative partitions as the spatial commutator. -/

noncomputable section

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K

def orderedJetProduct {D : Type*} (A : List D → L² →L[ℝ] L²) (U : List D → L²) (l : List D) : L² :=
  ((derivativePartitions l).map (fun p => A p.1 (U p.2))).sum

@[simp] theorem orderedJetProduct_nil {D : Type*}
    (A : List D → L² →L[ℝ] L²) (U : List D → L²) :
    orderedJetProduct A U [] = A [] (U []) := by
  simp [orderedJetProduct,derivativePartitions]

theorem orderedJetProduct_weakDerivative {D : Type*}
    (A : List D → L² →L[ℝ] L²) (U : List D → L²) (l : List D) (d : D) (e : Space)
    (h : ∀ p ∈ derivativePartitions l, IsSpatialWeakDerivative e (A p.1 (U p.2))
      (A (d::p.1) (U p.2)+A p.1 (U (d::p.2)))) :
    IsSpatialWeakDerivative e (orderedJetProduct A U l) (orderedJetProduct A U (d::l)) := by
  let L := derivativePartitions l
  let P (p : List D × List D) := A p.1 (U p.2)
  let Q (p : List D × List D) := A (d::p.1) (U p.2)
  let R (p : List D × List D) := A p.1 (U (d::p.2))
  have hDeriv (s : List (List D × List D)) (hs : ∀ p ∈ s, p ∈ L) :
      IsSpatialWeakDerivative e (s.map P).sum (s.map (fun p => Q p+R p)).sum := by
    induction s with
    | nil =>
      intro φ
      simp
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons] using (h p (hs p List.mem_cons_self)).add
        (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
  have hNext : orderedJetProduct A U (d::l) = (L.map (fun p => Q p+R p)).sum := by
    unfold orderedJetProduct
    simp only [derivativePartitions,List.map_append,List.map_map,List.sum_append,Function.comp_def]
    change (L.map Q).sum+(L.map R).sum = _
    rw [List.sum_map_add]
  rw [hNext]
  exact hDeriv L (fun _ hp => hp)

end ChaplyginBlowup
