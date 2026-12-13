import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Integrate the pointwise ordered-word force bound on a label slice.
The coefficient bounds are scalar and uniform in the label; taking the
spatial norm preserves the binomial factors. -/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

variable {V G : Type*} [MeasurableSpace V] [NormedAddCommGroup G]
    {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]

theorem memLp_and_lpNorm_le_of_orderedLeibniz {ν : Measure V} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (m : ℕ) (R g : V → G) (u : (j : ℕ) → V → E j) (b : ℕ → ℝ)
    (hR : AEStronglyMeasurable R ν) (hg : MemLp g p ν) (hu : ∀ j < m, MemLp (u j) p ν)
    (hb : ∀ j, 0 ≤ b j)
    (h : ∀ x, ‖R x‖ ≤ ‖g x‖ + ∑ j ∈ range m,
      ((m.choose (j+1):ℝ) * b (j+1)) * ‖u (m-(j+1)) x‖) :
    MemLp R p ν ∧ lpNorm R p ν ≤ lpNorm g p ν + ∑ j ∈ range m,
      ((m.choose (j+1):ℝ) * b (j+1)) * lpNorm (u (m-(j+1))) p ν := by
  let c (j : ℕ) : ℝ := (m.choose (j+1):ℝ) * b (j+1)
  let f (j : ℕ) : V → ℝ := c j • (fun x => ‖u (m-(j+1)) x‖)
  have hc (j : ℕ) : 0 ≤ c j := mul_nonneg (Nat.cast_nonneg _) (hb _)
  have hLower j (hj : j ∈ range m) : m-(j+1) < m := by
    have := mem_range.mp hj
    omega
  have hf j (hj : j ∈ range m) : MemLp (f j) p ν := ((hu _ (hLower j hj)).norm).const_smul (c j)
  let majorant : V → ℝ := (fun x => ‖g x‖) + ∑ j ∈ range m, f j
  have hMajorant : MemLp majorant p ν := hg.norm.add (memLp_finsetSum' _ hf)
  have hbound : ∀ x, ‖R x‖ ≤ majorant x := by
    intro x
    simpa only [majorant, Pi.add_apply, Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul, c] using h x
  refine ⟨hMajorant.mono' hR (Filter.Eventually.of_forall hbound), (lpNorm_mono_real hMajorant hbound).trans ?_⟩
  change lpNorm ((fun x => ‖g x‖) + ∑ j ∈ range m, f j) p ν ≤ _
  refine (lpNorm_add_le hg.norm hp).trans ?_
  rw [lpNorm_norm hg.aestronglyMeasurable]
  refine add_le_add_right ((lpNorm_sum_le hf hp).trans ?_) _
  apply Finset.sum_le_sum
  intro j hj
  change lpNorm (c j • (fun x => ‖u (m-(j+1)) x‖)) p ν ≤ c j * lpNorm (u (m-(j+1))) p ν
  rw [lpNorm_const_smul, lpNorm_norm (hu _ (hLower j hj)).aestronglyMeasurable]
  change ‖c j‖ * lpNorm (u (m-(j+1))) p ν ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (hc j)]

end ChaplyginBlowup.Ray
