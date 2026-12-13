import ChaplyginBlowup.ProfileCommonTimeGradeWeight
import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.ProfileCylinderMeasure
import ChaplyginBlowup.TransversePhysicalForcingMemLp

/-! The same physical cylinder and post-differentiation factor can be
used with one derivative weight for all retained time grades. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem profileCylinder_uniformTimeGradeWords {T w R : ℝ} (hT : 0 ≤ T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × (Space × ℝ) → E) (N : ℕ) (q : Icc (0:ℝ) T → ℝ)
    (D₂ D₀ A r : ℕ → ℝ) (hA : ∀ j ≤ N, 0 ≤ A j) (hr : ∀ j ≤ N, 0 ≤ r j) :
    let I := Icc (0:ℝ) T
    let J (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis (q t) F j t m
    let D := ∑ j ∈ range (N+1), (D₂ j+D₀ j)
    let A' := ∑ j ∈ range (N+1), A j
    let r' := 1+∑ j ∈ range (N+1), r j
    (∀ (t : I) j, j ≤ N → ∀ m,
      MemLp (J t j m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t j m) 2 (profileCylinderMeasure w R) ≤ D₂ j*weight m (A j) (r j) ∧
      MemLp (J t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t j m) ∞ (profileCylinderMeasure 0 R) ≤ D₀ j*weight m (A j) (r j)) →
    0 ≤ D ∧ 0 ≤ A' ∧ 1 ≤ r' ∧
    ∀ (t : I) j, j ≤ N → ∀ m,
      MemLp (J t j m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t j m) 2 (profileCylinderMeasure w R) ≤ D*weight (m+j) A' r' ∧
      MemLp (J t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t j m) ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+j) A' r' := by
  intro I J D A' r' hWords
  let t₀ : I := ⟨0,le_rfl,hT⟩
  have hUnit (j : ℕ) : weight 0 (A j) (r j) = 1 := by simp [weight]
  have hD₂ (j : ℕ) (hj : j ≤ N) : 0 ≤ D₂ j :=
    lpNorm_nonneg.trans (by simpa only [hUnit,mul_one] using (hWords t₀ j hj 0).2.1)
  have hD₀ (j : ℕ) (hj : j ≤ N) : 0 ≤ D₀ j :=
    lpNorm_nonneg.trans (by simpa only [hUnit,mul_one] using (hWords t₀ j hj 0).2.2.2)
  obtain ⟨hD,hA',hr',hDom⟩ := profile_weight_uniform_of_timeGrades N (fun j => D₂ j+D₀ j) A r
    (fun j hj => add_nonneg (hD₂ j hj) (hD₀ j hj)) hA hr
  refine ⟨hD,hA',hr',?_⟩
  intro t j hj m
  have h := hWords t j hj m
  have hW : 0 ≤ weight m (A j) (r j) := by
    have := hr j hj
    unfold weight
    positivity
  refine ⟨h.1,h.2.1.trans ?_,h.2.2.1,h.2.2.2.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hD₀ j hj)) hW).trans (hDom j hj m)
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hD₂ j hj)) hW).trans (hDom j hj m)

end ChaplyginBlowup.Acoustic
