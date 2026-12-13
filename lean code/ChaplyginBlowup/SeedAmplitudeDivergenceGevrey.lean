import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.VectorPotential

/-! The two scalar terms in the first acoustic velocity coefficient
carry respectively one and three powers of the Mach parameter. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

theorem SpatialGevreyL2.divergence {a : Space → Space} (ha : ContDiff ℝ ∞ a)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (h : SpatialGevreyL2 a A R) :
    SpatialGevreyL2 (ChaplyginBlowup.divergence a)
      ((∑ i : Fin 3, ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*(4*R*A)) (4*R) := by
  let P (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  let D (i : Fin 3) (x : Space) := fderiv ℝ a x (axis i)
  let F (i : Fin 3) := P i ∘ D i
  have hDiff (i : Fin 3) : ContDiff ℝ ∞ (D i) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ ha.contDiffOn)
  have hF (i : Fin 3) : ContDiff ℝ ∞ (F i) := (P i).contDiff.comp (hDiff i)
  have hG (i : Fin 3) : SpatialGevreyL2 (F i) (‖P i‖*(4*R*A)) (4*R) :=
    (h.directional ha hA hR i).postcomp (hDiff i) (P i)
  have hD : ChaplyginBlowup.divergence a = fun x => ∑ i, F i x := by
    funext x
    exact VectorPotential.divergence_eq_coordinate_sum a x
  rw [hD]
  have hOut := SpatialGevreyL2.finset_sum univ (fun i _ => hF i) (fun i _ => hG i)
  rw [← sum_mul] at hOut
  exact hOut

set_option maxHeartbeats 11200000 in
theorem seedFirstAcoustic_amplitudeDivergence_grades {a : Space → Space} {q : Space → Space →L[ℝ] ℝ}
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    {A C R μ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (haG : SpatialGevreyL2 a (A*μ) R) (hqG : SpatialGevreySup q (C*μ^2) R) :
    let E := ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)
    let K₁ := (∑ i : Fin 3, ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*(4*R*A)
    let K₂ := ‖E‖*C*A
    SpatialGevreyL2 (fun x => q x (a x)) (K₂*μ^3) (4*R) ∧
    SpatialGevreyL2 (ChaplyginBlowup.divergence a) (K₁*μ) (4*R) ∧
    SpatialGevreyL2 (fun x => q x (a x)-ChaplyginBlowup.divergence a x) ((K₁+K₂)*μ) (4*R) := by
  intro E K₁ K₂
  have hD := haG.divergence ha (mul_nonneg hA hμ) hR
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hD₁ : SpatialGevreyL2 (ChaplyginBlowup.divergence a) (K₁*μ) (4*R) := by
    convert hD using 1
    dsimp only [K₁]
    ring
  have hP := SpatialGevreyL2.bilinear E hq ha (mul_nonneg hC (sq_nonneg μ))
    (mul_nonneg hA hμ) hR hqG haG
  have hP₁ : SpatialGevreyL2 (fun x => q x (a x)) (K₂*μ^3) (4*R) := by
    have he : ‖E‖*(C*μ^2)*(A*μ) = K₂*μ^3 := by dsimp only [K₂]; ring
    rw [← he]
    exact spatialGevreyL2_mono (by positivity) (by positivity) le_rfl (by linarith) hP
  refine ⟨hP₁,hD₁,?_⟩
  have hSq : μ^2 ≤ 1 := pow_le_one₀ hμ hμ₁
  have hCube : μ^3 ≤ μ := calc
    _ = μ^2*μ := pow_succ _ 2
    _ ≤ 1*μ := mul_le_mul_of_nonneg_right hSq hμ
    _ = μ := one_mul μ
  have hP₂ : SpatialGevreyL2 (fun x => q x (a x)) (K₂*μ) (4*R) :=
    spatialGevreyL2_mono (mul_nonneg hK₂ (pow_nonneg hμ _)) (by positivity)
      (mul_le_mul_of_nonneg_left hCube hK₂) le_rfl hP₁
  have hD₂ : ContDiff ℝ ∞ (ChaplyginBlowup.divergence a) := by
    rw [show ChaplyginBlowup.divergence a = (fun x => ∑ i : Fin 3,
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (directional (axis i) a x)) from
        funext (VectorPotential.divergence_eq_coordinate_sum a)]
    exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ ha.contDiffOn))
  have hG := hP₂.add (hq.clm_apply ha) hD₂.neg (hD₁.neg hD₂)
  simpa only [sub_eq_add_neg,add_mul,add_comm (K₁*μ) (K₂*μ)] using hG

end ChaplyginBlowup.Seed
