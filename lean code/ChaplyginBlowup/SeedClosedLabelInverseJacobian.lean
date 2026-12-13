import ChaplyginBlowup.SeedClosedTimeSpatialJacobianCommutation
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.DerivativeWeightRingInverse
import ChaplyginBlowup.ConjugatingWeight

/-! On each closed time slice, the same material Jacobian has a
smooth inverse. Only the zeroth-order cap of that inverse is used
to bound its higher spatial derivatives. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem one_le_seed_conjugatingWeight {a R : ℝ} (ha : 0 ≤ a) (x : Space) :
    1 ≤ conjugatingWeight a R x := by
  unfold conjugatingWeight
  exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (div_nonneg ha (by norm_num))

set_option maxHeartbeats 5000000 in
theorem closed_label_inverse_jacobian_jets {T a R H K A r : ℝ} {X v : SpaceTime → Space}
    (ht : 0 < T) (ha : 0 ≤ a) (hH : 1 ≤ H) (hK : 1 ≤ K) (hA : 0 ≤ A) (hr : 1 ≤ r)
    (flow : ClosedSlabFlowRegularity T X v) :
    let I := Icc (0:ℝ) T
    let F (t : I) (x : Space) := velocityJacobian X (t,x)
    let G (t : I) (x : Space) := inverseFlowJacobian X (t,x)
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) →
    (∀ t x, ‖G t x‖ ≤ K) →
    (∀ t m x, conjugatingWeight a R x * ‖iteratedFDeriv ℝ m (fun y => F t y-1) x‖ ≤ H*weight m A r) →
    ∀ t : I, ContDiff ℝ ∞ (G t) ∧
      ∀ m x, ‖iteratedFDeriv ℝ m (G t) x‖ ≤ K*weight m A (r*(K*H+2)*Real.exp A) := by
  intro I F G smooth low field t
  have hsF : ContDiff ℝ ∞ (F t) :=
    (closedSlab_spatialJacobian_time_derivative ht smooth).1.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have hU (x : Space) : IsUnit (F t x) := flow.jacobian_isUnit t x
  have hsG : ContDiff ℝ ∞ (G t) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨u,hu⟩ := hU x
    have inverse : ContDiffAt ℝ ∞ (Ring.inverse : (Space →L[ℝ] Space) → (Space →L[ℝ] Space)) (F t x) :=
      hu ▸ contDiffAt_ringInverse ℝ u
    exact inverse.comp x hsF.contDiffAt
  refine ⟨hsG,fun m x => ?_⟩
  have graded (n : ℕ) (hn : 0 < n) :
      ‖iteratedFDerivWithin ℝ n (F t) (univ : Set Space) x‖ ≤ H*weight n A r := by
    have same : iteratedFDeriv ℝ n (fun y => F t y-1) x = iteratedFDeriv ℝ n (F t) x := by
      have hf := (contDiff_infty.mp hsF n).contDiffAt (x := x)
      change iteratedFDeriv ℝ n (F t - (fun _ => 1)) x = _
      rw [iteratedFDeriv_sub_apply hf contDiffAt_const,iteratedFDeriv_const_of_ne hn.ne',Pi.zero_apply,sub_zero]
    rw [iteratedFDerivWithin_univ,← same]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_seed_conjugatingWeight ha x)).trans (field t n x)
  have read := norm_iteratedFDerivWithin_ringInverse_le_weight (mem_univ x) uniqueDiffOn_univ
    hsF.contDiffOn (fun y _ => hU y) hA (zero_le_one.trans hH) (zero_le_one.trans hr)
    (low t x) graded m
  have eq : Ring.inverse ∘ F t = G t := rfl
  simpa only [iteratedFDerivWithin_univ,eq] using read

end ChaplyginBlowup.Seed
