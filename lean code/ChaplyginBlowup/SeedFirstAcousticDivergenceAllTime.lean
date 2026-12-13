import ChaplyginBlowup.SeedClosedDivergenceAllTime
import ChaplyginBlowup.SeedUniformTimeProduct
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade

/-! The scalar coefficient in the velocity part of the first acoustic
primitive. Its differentiated divergence is paid by the time jet of a,
and the logarithmic pressure gradient retains two Mach powers. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem firstAcoustic_divergence_all_time_grades (n : ℕ) {T H μ : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (t : Icc (0:ℝ) T)
    (a : SpaceTime → Space) (q : SpaceTime → Space →L[ℝ] ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let e (i : ℕ) : ℕ := if i = 0 then 1 else 2
    let f (z : SpaceTime) := q z (a z)-spatialDivergence a z
    let L := ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)
    let B := (2:ℝ)^n*‖L‖+4*∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
    ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ q S →
    (∀ i ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) q (t,x)) (H*μ^2) H) →
    (∀ i ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) a (t,x)) (H*μ^(e i)) H) →
    ContDiffOn ℝ ∞ f S ∧ ∀ i ≤ n, SpatialGevreyL2
      (fun x => orderedDerivativeWithin S (d i) f (t,x)) (B*H^2*μ^(e i)) (4*H) := by
  intro S d e f L B sa sq gq ga
  obtain ⟨sdiv,div⟩ := spatialDivergence_closed_time_grade hT a sa
  refine ⟨(sq.clm_apply sa).sub sdiv,?_⟩
  intro i hi
  let F (z : SpaceTime) := L (q z) (a z)
  let ε := μ^(e i)
  have htr : 0 ≤ ∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have decay (k : ℕ) : μ^(e k) ≤ μ := by
    calc
      _ ≤ μ^1 := pow_le_pow_of_le_one hμ hu (by dsimp only [e]; split <;> decide)
      _ = μ := pow_one _
  have prod := bilinear_time_uniform_grade L hT hH (mul_nonneg hH (sq_nonneg μ)) (mul_nonneg hH hμ)
    i t q a sq sa (fun k hk => gq k (hk.trans hi)) (fun k hk => spatialGevreyL2_mono
      (mul_nonneg hH (pow_nonneg hμ _)) hH (mul_le_mul_of_nonneg_left (decay k) hH) le_rfl (ga k (hk.trans hi)))
  have μ₃ : μ^3 ≤ ε := pow_le_pow_of_le_one hμ hu (by dsimp only [e]; split <;> decide)
  have budget : (2:ℝ)^i*(‖L‖*(H*μ^2)*(H*μ)) ≤ ((2:ℝ)^n*‖L‖*H^2)*ε := calc
    _ = ((2:ℝ)^i*‖L‖*H^2)*μ^3 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (norm_nonneg L)) (sq_nonneg H))
      μ₃ (pow_nonneg hμ _) (by positivity)
  have product : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) F (t,x))
      (((2:ℝ)^n*‖L‖*H^2)*ε) (4*H) := spatialGevreyL2_mono (by positivity) (by positivity) budget (by linarith) prod
  have divergence := div t i (mul_nonneg hH (pow_nonneg hμ _)) hH (ga i hi)
  have joint := closedWord_sub_spatial_grade hT t (d i) F (spatialDivergence a) (sq.clm_apply sa) sdiv product divergence
  have height : B*H^2*μ^(e i) = ((2:ℝ)^n*‖L‖*H^2)*ε+
      (∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖)*(4*H*(H*μ^(e i))) := by
    dsimp only [B,ε]
    ring
  rw [height]
  exact joint

end ChaplyginBlowup.Seed
