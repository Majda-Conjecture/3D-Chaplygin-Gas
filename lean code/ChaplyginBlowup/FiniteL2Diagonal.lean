import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Basic

/-! The same operator on every coordinate of a finite Euclidean array
has the original operator bound, independently of the number of words. -/

noncomputable section

open ContinuousLinearMap Finset
open scoped ENNReal
namespace ChaplyginBlowup

variable {ι E F G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev FiniteL2Array (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def finiteL2Diagonal (ι : Type*) [Fintype ι] (A : E →L[ℝ] F) : FiniteL2Array ι E →L[ℝ] FiniteL2Array ι F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => A.comp (PiLp.proj 2 (fun _ : ι => E) i)))

@[simp] theorem finiteL2Diagonal_apply (A : E →L[ℝ] F) (v : FiniteL2Array ι E) (i : ι) :
    finiteL2Diagonal ι A v i = A (v i) := rfl

theorem norm_finiteL2Diagonal_le (ι : Type*) [Fintype ι] (A : E →L[ℝ] F) : ‖finiteL2Diagonal ι A‖ ≤ ‖A‖ := by
  apply (finiteL2Diagonal ι A).opNorm_le_bound (norm_nonneg A)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [finiteL2Diagonal_apply,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (A.le_opNorm _)

theorem finiteL2Diagonal_comp (ι : Type*) [Fintype ι] (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    finiteL2Diagonal ι (A.comp B) = (finiteL2Diagonal ι A).comp (finiteL2Diagonal ι B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

theorem finiteL2Diagonal_id (ι : Type*) [Fintype ι] :
    finiteL2Diagonal ι (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ (FiniteL2Array ι E) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

def finiteL2DiagonalMap (ι : Type*) [Fintype ι] :
    (E →L[ℝ] F) →L[ℝ] (FiniteL2Array ι E →L[ℝ] FiniteL2Array ι F) := by
  let L : (E →L[ℝ] F) →ₗ[ℝ] (FiniteL2Array ι E →L[ℝ] FiniteL2Array ι F) :=
    { toFun := finiteL2Diagonal ι
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        apply PiLp.ext
        intro i
        rfl
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        apply PiLp.ext
        intro i
        rfl }
  exact L.mkContinuous 1 (fun A => by
    change ‖finiteL2Diagonal ι A‖ ≤ 1*‖A‖
    simpa only [one_mul] using norm_finiteL2Diagonal_le ι A)

@[simp] theorem finiteL2DiagonalMap_apply (ι : Type*) [Fintype ι] (A : E →L[ℝ] F) :
    finiteL2DiagonalMap ι A = finiteL2Diagonal ι A := rfl

end ChaplyginBlowup
