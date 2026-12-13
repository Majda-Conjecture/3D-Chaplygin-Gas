import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Produce the actual operator derivatives consumed by the symmetric
Cauchy construction from a smooth, bounded physical coefficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orderedDerivative_norm_le_of_tensor_bound {a : Space → E}
    (ha : ContDiff ℝ ∞ a) (C : ℕ → ℝ)
    (hC : ∀ m x, ‖iteratedFDeriv ℝ m a x‖ ≤ C m)
    (l : List Space) (x : Space) :
    ‖orderedDerivative l a x‖ ≤ C l.length*∏ i : Fin l.length, ‖l.get i‖ := by
  have hf := iteratedFDeriv_apply_directionWord l.length l.get ha x
  rw [List.ofFn_get] at hf
  rw [← hf]
  exact ((iteratedFDeriv ℝ l.length a x).le_opNorm l.get).trans
    (mul_le_mul_of_nonneg_right (hC l.length x) (Finset.prod_nonneg fun i _ => norm_nonneg (l.get i)))

theorem norm_iteratedFDeriv_le_of_spatialGevrey_bound {a : Space → E} (ha : ContDiff ℝ ∞ a)
    {C R : ℝ}
    (h : ∀ (l : List (Fin 3)) x, ‖orderedDerivative (l.map axis) a x‖ ≤
      C*R^l.length*(l.length.factorial:ℝ)^2) :
    ∀ m x, ‖iteratedFDeriv ℝ m a x‖ ≤ C*(3*R)^m*(m.factorial:ℝ)^2 := by
  intro m x
  refine (norm_iteratedFDeriv_le_sum_coordinateWord m ha x).trans ?_
  calc
    _ ≤ ∑ _i : Fin m → Fin 3, C*R^m*(m.factorial:ℝ)^2 :=
      Finset.sum_le_sum fun i _ => by simpa only [List.length_ofFn] using h (List.ofFn i) x
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 9300000 in
theorem exists_orderedSpatialMultiplication {a : Space → K →L[ℝ] K} (ha : ContDiff ℝ ∞ a)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hBound : ∀ m x, ‖iteratedFDeriv ℝ m a x‖ ≤ C m) :
    ∃ A : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K,
      (∀ l, ‖A l‖ ≤ C l.length*∏ i : Fin l.length, ‖l.get i‖) ∧
      (∀ l u, (A l u : Space → K) =ᵐ[volume] fun x => orderedDerivative l a x (u x)) ∧
      ∀ l e {u v}, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (A l u) (A l v+A (e::l) u) := by
  let D := fun l => orderedDerivative l a
  let M (l : List Space) := ∏ i : Fin l.length, ‖l.get i‖
  have hM (l : List Space) : 0 ≤ M l := Finset.prod_nonneg fun i _ => norm_nonneg (l.get i)
  have hMcons (e : Space) (l : List Space) : M (e::l) = ‖e‖*M l := by
    change (∏ i : Fin (l.length+1), ‖(e::l).get i‖) = ‖e‖*M l
    exact Fin.prod_univ_succ (fun i : Fin (l.length+1) => ‖(e::l).get i‖)
  have hD (l : List Space) : ContDiff ℝ ∞ (D l) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ ha.contDiffOn)
  have hV (l : List Space) (x : Space) : ‖D l x‖ ≤ C l.length*M l :=
    orderedDerivative_norm_le_of_tensor_bound ha C hBound l x
  have hMem (l : List Space) : MemLp (D l) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (hD l).continuous.aestronglyMeasurable _ (Eventually.of_forall (hV l))
  let A (l : List Space) := spatialCoefficientL2 (hMem l)
  refine ⟨A,fun l => spatialCoefficientL2_norm_le (hMem l) (mul_nonneg (hC _) (hM l))
    (Eventually.of_forall (hV l)),fun l u => spatialCoefficientL2_ae (hMem l) u,?_⟩
  intro l e u v huv
  have hDeriv (x : Space) : ‖fderiv ℝ (D l) x‖ ≤ C (l.length+1)*M l := by
    apply opNorm_le_bound _ (mul_nonneg (hC _) (hM l))
    intro y
    change ‖D (y::l) x‖ ≤ _
    refine (hV (y::l) x).trans_eq ?_
    rw [hMcons,List.length_cons]
    ring
  exact huv.coefficient_of_successor (hMem l) (hMem (e::l)) ((hD l).of_le (by simp))
    (mul_nonneg (hC _) (hM l)) hDeriv rfl

end ChaplyginBlowup
