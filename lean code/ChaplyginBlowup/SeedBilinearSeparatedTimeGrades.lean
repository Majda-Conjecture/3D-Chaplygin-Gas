import ChaplyginBlowup.SeedBilinearHigherTimeGrades

/-! Separate the constant of a background coefficient from the angular
Gevrey amplitude of a profile. Only the latter contains the angle factorial.
A positive time derivative of either factor supplies the extra Mach power. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem bilinear_separated_time_grades {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hu : μ ≤ 1)
    (a b n : ℕ) (t : Icc (0:ℝ) T) (u : SpaceTime → E) (v : SpaceTime → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) : ℕ := if k = 0 then 0 else 1
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) u (t,x)) (A*μ^(a+e k)) R) →
    (∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) v (t,x)) (B*μ^(b+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x))
      ((2:ℝ)^n*(‖P‖*A*B)*μ^(a+b+e n)) (2*R) := by
  intro S d e su sv gu gv
  have g := bilinear_higher_closed_time_gevrey P hT n t u v (fun k => A*μ^(a+e k))
    (fun k => B*μ^(b+e k)) hR su sv (fun k hk => ⟨by positivity,gu k hk⟩) (fun k hk => ⟨by positivity,gv k hk⟩)
  refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl g
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*((‖P‖*A*B)*μ^(a+b+e n)) := by
      apply sum_le_sum
      intro k hk
      have ord : a+b+e n ≤ (a+e k)+(b+e (n-k)) := by
        have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [e]
        split <;> split <;> split <;> omega
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ = (‖P‖*A*B)*μ^((a+e k)+(b+e (n-k))) := by simp only [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ hu ord) (by positivity)
    _ = _ := by
      rw [← sum_mul]
      have hs : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by exact_mod_cast n.sum_range_choose
      rw [hs]
      ring

end ChaplyginBlowup.Seed
