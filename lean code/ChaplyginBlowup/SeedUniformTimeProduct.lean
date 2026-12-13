import ChaplyginBlowup.SeedBilinearHigherTimeGrades

/-! The sound component of the longitudinal inverse needs the vector
remainder at order μ², including at positive time orders. -/
noncomputable section
open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem bilinear_time_uniform_grade {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R A B : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) (t : Icc (0:ℝ) T)
    (u : SpaceTime → E) (v : SpaceTime → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) u (t,x)) A R) →
    (∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) v (t,x)) B R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x))
      ((2:ℝ)^n*(‖P‖*A*B)) (2*R) := by
  intro S d hu hv gu gv
  have g := bilinear_higher_closed_time_gevrey P hT n t u v (fun _ => A) (fun _ => B)
    hR hu hv (fun k hk => ⟨hA,gu k hk⟩) (fun k hk => ⟨hB,gv k hk⟩)
  have hs : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by exact_mod_cast n.sum_range_choose
  simpa only [← sum_mul,hs] using g

end ChaplyginBlowup.Seed
