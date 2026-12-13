import ChaplyginBlowup.SpatialWeakCommutator
import ChaplyginBlowup.SpatialWeakOperator

/-! The exact weak derivative family of a spatial operator applied to Sobolev data. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem spatialWeakCommutator_sub
    (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (u v : List Space → HilbertSpatialL2 K) (l : List Space) :
    spatialWeakCommutator B (fun i => u i - v i) l =
      spatialWeakCommutator B u l - spatialWeakCommutator B v l := by
  unfold spatialWeakCommutator
  induction (commutatorPartitions l) with
  | nil => simp
  | cons p ps ih =>
    simp only [map_sub] at ih
    simp only [List.map_cons,List.sum_cons,map_sub]
    rw [ih]
    abel

set_option maxHeartbeats 2200000 in
theorem HasSpatialWeakDerivativesTo.operatorProduct {n : ℕ}
    {q : List Space → HilbertSpatialL2 K} (hq : HasSpatialWeakDerivativesTo n q)
    (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (hB : ∀ l : List Space, l.length < n → ∀ e : Space, ∀ u : HilbertSpatialL2 K,
      Tendsto (fun i => spatialDifferenceCommutator e (differenceStep i) (B l) u) atTop
        (𝓝 (B (e :: l) u))) :
    HasSpatialWeakDerivativesTo n (fun l => B [] (q l) + spatialWeakCommutator B q l) := by
  intro l e hl
  have h₀ : ([] : List Space).length < n := (Nat.zero_le l.length).trans_lt hl
  have hFirst := IsSpatialWeakDerivative.operator_of_commutator (B []) (B [e])
    (hq l e hl) (hB [] h₀ e (q l))
  have hTail := spatialWeakCommutator_has_derivative B q e l (by
    intro p hp
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    have hRight := commutatorPartitions_right_length hp
    have hLeft : p.1.length < n := by omega
    rw [add_comm]
    exact IsSpatialWeakDerivative.operator_of_commutator (B p.1) (B (e :: p.1))
      (hq p.2 e (hRight.trans hl)) (hB p.1 hLeft e (q p.2)))
  convert hFirst.add hTail using 1
  abel

end ChaplyginBlowup
