import ChaplyginBlowup.FiniteL2Diagonal
import Mathlib.Data.Fintype.BigOperators

/-! A product along one fixed split of the positions has the Euclidean
product bound. Reindexing retains each occurrence of a repeated coordinate. -/

noncomputable section

open Finset ContinuousLinearMap
namespace ChaplyginBlowup

variable {ι α β E F G : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 2700000 in
theorem norm_finiteL2_bilinear_reindex_le (e : ι ≃ α × β) (B : E →L[ℝ] F →L[ℝ] G)
    (u : FiniteL2Array α E) (v : FiniteL2Array β F) :
    ‖(WithLp.toLp 2 (fun i => B (u (e i).1) (v (e i).2)) : FiniteL2Array ι G)‖ ≤
      ‖B‖*‖u‖*‖v‖ := by
  have hR : 0 ≤ ‖B‖*‖u‖*‖v‖ := mul_nonneg (mul_nonneg B.opNorm_nonneg (norm_nonneg u)) (norm_nonneg v)
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i, ‖B‖^2*(‖u (e i).1‖^2*‖v (e i).2‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖B (u (e i).1) (v (e i).2)‖^2 ≤ _
      have h := ((B (u (e i).1)).le_opNorm (v (e i).2)).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm (u (e i).1)) (norm_nonneg _))
      rw [← mul_assoc,← mul_pow,← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg B.opNorm_nonneg (norm_nonneg _))
        (norm_nonneg _))).mpr h
    _ = ‖B‖^2*(∑ p : α × β, ‖u p.1‖^2*‖v p.2‖^2) := by
      rw [← Finset.mul_sum]
      apply congrArg (fun x : ℝ => ‖B‖^2*x)
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, mul_assoc]

end ChaplyginBlowup
