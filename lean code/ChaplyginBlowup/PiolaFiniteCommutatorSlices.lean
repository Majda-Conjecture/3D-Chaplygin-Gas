import ChaplyginBlowup.PiolaFiniteSpatialRegularity
import ChaplyginBlowup.PiolaCommutatorTimeSlices

/-! Each term in the projected commutator has a genuine L² representative.
The time slices retain the Leibniz expansion of the same field. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem FinitePiolaSpatialCoefficients.commutator_slices_ae {T : ℝ} {n k : ℕ} (hn : 4 ≤ n)
    {A : List Space → SpaceTime → Space →L[ℝ] Space} (hA : FinitePiolaSpatialCoefficients T n A)
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    (l : List Space) (hl : l.length ≤ k+1) (hm : l.length ≤ n) :
    let V := (slabSpatialSlices T).symm
    let C (p : List Space) := piolaSlabProduct (A p)
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      V (spatialProductCommutator C u l) t x =
        ((commutatorPartitions l).map (fun p => A p.1 (t,x) (V (u p.2) t x))).sum := by
  intro V C
  let P (p : List Space × List Space) : spaceFirstL2 T := C p.1 (u p.2)
  have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p ∈ commutatorPartitions l) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, V (s.map P).sum t x =
        (s.map (fun p => A p.1 (t,x) (V (u p.2) t x))).sum := by
    induction s with
    | nil =>
      simp only [List.map_nil,List.sum_nil,map_zero]
      filter_upwards [Lp.coeFn_zero SpatialL2 2 (timeMeasure T)] with t ht
      change (0 : TimeL2 T SpatialL2) t = 0 at ht
      rw [ht]
      exact Lp.coeFn_zero Space 2 volume
    | cons p s ih =>
      have hp := hs p List.mem_cons_self
      have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
      have hP := hA.product_slices_ae hn u hu p.2 p.1 (hLen.symm ▸ hl) (hLen.symm ▸ hm)
      have hS := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,map_add]
      filter_upwards [Lp.coeFn_add (V (P p)) (V (s.map P).sum),hS,hP] with t ht hd hp
      change (V (P p)+V (s.map P).sum) t = V (P p) t+V (s.map P).sum t at ht
      rw [ht]
      filter_upwards [Lp.coeFn_add (V (P p) t) (V (s.map P).sum t),hd,hp] with x hx hd hp
      rw [show (V (P p) t+V (s.map P).sum t) x = V (P p) t x+V (s.map P).sum t x from hx,hd]
      change V (piolaSlabProduct (A p.1) (u p.2)) t x + _ = _
      rw [hp]
  exact hSum (commutatorPartitions l) (fun _ hp => hp)

end ChaplyginBlowup.Acoustic
