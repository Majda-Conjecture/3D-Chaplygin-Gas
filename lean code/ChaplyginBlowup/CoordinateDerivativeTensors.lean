import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.Equation
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Identify coordinate words with the actual Fréchet tensors, as in
Euler/DivCurlTensorRecovery.lean at revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
Expanding in the orthonormal Cartesian basis gives an explicit norm
bound and avoids an unspecified constant at each derivative order. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_apply_directionWord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (w : Fin n → X) {f : X → E} (hf : ContDiff ℝ ∞ f) (x : X) :
    iteratedFDeriv ℝ n f x w = orderedDerivative (List.ofFn w) f x := by
  induction n generalizing x with
  | zero => simp [orderedDerivative]
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      ((contDiff_iff_continuous_differentiable.mp hf).2 n (ENat.natCast_lt_top n)).differentiableAt
    rw [hd.iteratedFDeriv_succ_apply_left']
    have he : (fun y => iteratedFDeriv ℝ n f y (Fin.tail w)) =
        orderedDerivative (List.ofFn (Fin.tail w)) f := funext fun y => ih (Fin.tail w) y
    rw [he,List.ofFn_succ] <;> rfl

theorem iteratedFDeriv_apply_coordinateWord (n : ℕ) (w : Fin n → Fin 3)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (x : Space) :
    iteratedFDeriv ℝ n f x (fun i => axis (w i)) = orderedDerivative ((List.ofFn w).map axis) f x := by
  simpa only [List.map_ofFn,Function.comp_def] using
    iteratedFDeriv_apply_directionWord n (fun i => axis (w i)) hf x

theorem tensor_apply_sum_coordinates {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {n : ℕ} (b : ι → X) (c : X → ι → ℝ)
    (hc : ∀ x, (∑ i, c x i • b i) = x)
    (A : X [×n]→L[ℝ] E) (u : Fin n → X) :
    A u = ∑ w : Fin n → ι, (∏ i, c (u i) (w i)) • A (fun i => b (w i)) := by
  calc
    _ = A (fun i => ∑ j, c (u i) j • b j) := congrArg A (funext fun j => hc (u j)).symm
    _ = _ := by rw [A.map_sum]; simp only [A.map_smul_univ]

theorem tensor_norm_le_sum_coordinates {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {n : ℕ} (b : ι → X) (c : X → ι → ℝ)
    (hc : ∀ x, (∑ i, c x i • b i) = x) (hcoord : ∀ x i, ‖c x i‖ ≤ ‖x‖)
    (A : X [×n]→L[ℝ] E) :
    ‖A‖ ≤ ∑ w : Fin n → ι, ‖A (fun i => b (w i))‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro u
  rw [tensor_apply_sum_coordinates b c hc,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul,norm_prod,mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => norm_nonneg (c (u i) (w i))) (fun i _ => hcoord (u i) (w i))) (norm_nonneg _)

private theorem sum_spatial_coordinates (x : Space) : (∑ i : Fin 3, x i • axis i) = x := by
  simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

theorem tensor_apply_sum_coordinateWord {n : ℕ} (A : Space [×n]→L[ℝ] E) (u : Fin n → Space) :
    A u = ∑ w : Fin n → Fin 3, (∏ i, u i (w i)) • A (fun i => axis (w i)) :=
  tensor_apply_sum_coordinates axis (fun x i => x i) sum_spatial_coordinates A u

theorem tensor_norm_le_sum_coordinateWord {n : ℕ} (A : Space [×n]→L[ℝ] E) :
    ‖A‖ ≤ ∑ w : Fin n → Fin 3, ‖A (fun i => axis (w i))‖ :=
  tensor_norm_le_sum_coordinates axis (fun x i => x i) sum_spatial_coordinates PiLp.norm_apply_le A

theorem norm_iteratedFDeriv_le_sum_coordinateWord (n : ℕ) {f : Space → E}
    (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ w : Fin n → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) f x‖ := by
  simpa only [iteratedFDeriv_apply_coordinateWord n _ hf] using
    tensor_norm_le_sum_coordinateWord (iteratedFDeriv ℝ n f x)

set_option maxHeartbeats 7300000 in
theorem iteratedFDeriv_memLp_of_coordinateWord (n : ℕ) {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (h : ∀ w : Fin n → Fin 3,
      MemLp (orderedDerivative ((List.ofFn w).map axis) f) 2 (volume : Measure Space)) :
    MemLp (iteratedFDeriv ℝ n f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ n f) 2 (volume : Measure Space) ≤
        ∑ w : Fin n → Fin 3, lpNorm (orderedDerivative ((List.ofFn w).map axis) f) 2 volume := by
  let P (w : Fin n → Fin 3) (x : Space) := ‖orderedDerivative ((List.ofFn w).map axis) f x‖
  let G := ∑ w : Fin n → Fin 3, P w
  have hP (w : Fin n → Fin 3) : MemLp (P w) 2 (volume : Measure Space) := (h w).norm
  have hG : MemLp G 2 (volume : Measure Space) := memLp_finsetSum' _ (fun w _ => hP w)
  have hF : AEStronglyMeasurable (iteratedFDeriv ℝ n f) (volume : Measure Space) :=
    (hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).aestronglyMeasurable
  have hPt (x : Space) : ‖iteratedFDeriv ℝ n f x‖ ≤ G x := by
    simpa only [G,Finset.sum_apply,P] using norm_iteratedFDeriv_le_sum_coordinateWord n hf x
  refine ⟨hG.mono hF (Eventually.of_forall fun x => (hPt x).trans (le_abs_self _)), ?_⟩
  refine (lpNorm_mono_real hG hPt).trans ((lpNorm_sum_le (fun w _ => hP w) (by norm_num)).trans_eq ?_)
  exact Finset.sum_congr rfl fun w _ => lpNorm_norm (h w).1 2

end ChaplyginBlowup
