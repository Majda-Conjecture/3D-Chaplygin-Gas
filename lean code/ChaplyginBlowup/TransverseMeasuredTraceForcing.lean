import ChaplyginBlowup.FiniteL2FrozenTraceForcing
import ChaplyginBlowup.TransverseMeasuredLeibniz

/-! The spatial slice bound for the actual differentiated trace force. A
single time normalization multiplies the direct force and each solution word,
and is constant with respect to the label directions. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.TimeSobolev

variable {V D E ι : Type*} [MeasurableSpace V] [Fintype ι]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3800000 in
theorem memLp_and_lpNorm_finiteL2Trace_frozen_forcing_le {ν : Measure V} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : ℝ} (t : Icc (0:ℝ) T) (q : ℝ) {O : Set D} (hO : IsOpen O)
    (label : V → D) (hLabel : ∀ z, label z ∈ O) (d : ι → D)
    (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O)
    (m : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hCoeff : ∀ j, 0 < j → j ≤ m → ∀ z, ‖orderedWordJet d (fun y => A y t) (label z) j‖ ≤ b j) :
    let R (z : V) (y : D) := traceClmApply T (A y-A (label z)) (W y)+g y
    let Rm (z : V) (w : Fin m → ι) := iteratedFDerivWithin ℝ m (R z) O (label z) (d ∘ w)
    let F (z : V) := q • finiteL2Trace (Rm z) t
    let G (z : V) := q • orderedWordJet d (fun y => g y t) (label z) m
    let U (k : ℕ) (z : V) := q • orderedWordJet d (fun y => W y t) (label z) k
    AEStronglyMeasurable F ν → MemLp G p ν → (∀ k < m, MemLp (U k) p ν) →
      MemLp F p ν ∧ lpNorm F p ν ≤ lpNorm G p ν + ∑ j ∈ range m,
        ((m.choose (j+1):ℝ)*b (j+1))*lpNorm (U (m-(j+1))) p ν := by
  intro R Rm F G U hF hG hU
  apply Ray.memLp_and_lpNorm_le_of_orderedLeibniz hp m F G U b hF hG hU hb
  intro z
  let a (j : ℕ) := ‖orderedWordJet d (fun y => A y t) (label z) j‖
  let u (j : ℕ) := ‖orderedWordJet d (fun y => W y t) (label z) j‖
  have hPoint := norm_finiteL2Trace_frozen_forcing_le t hO (hLabel z) d A W g hA hW hg m
  change ‖finiteL2Trace (Rm z) t‖ ≤ ‖orderedWordJet d (fun y => g y t) (label z) m‖ +
    ∑ j ∈ range m, (m.choose (j+1):ℝ)*(a (j+1)*u (m-(j+1))) at hPoint
  have hScaled := mul_le_mul_of_nonneg_left hPoint (norm_nonneg q)
  simp only [mul_add, Finset.mul_sum] at hScaled
  change ‖q • finiteL2Trace (Rm z) t‖ ≤ ‖q • orderedWordJet d (fun y => g y t) (label z) m‖ +
    ∑ j ∈ range m, ((m.choose (j+1):ℝ)*b (j+1))*
      ‖q • orderedWordJet d (fun y => W y t) (label z) (m-(j+1))‖
  simp only [norm_smul]
  refine hScaled.trans (add_le_add_right (Finset.sum_le_sum fun j hj => ?_) _)
  have hUpper := hCoeff (j+1) (Nat.zero_lt_succ j) (Nat.succ_le_of_lt (mem_range.mp hj)) z
  calc
    _ = ((m.choose (j+1):ℝ)*a (j+1))*(‖q‖*u (m-(j+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end ChaplyginBlowup.TimeSobolev
