import ChaplyginBlowup.OrderedDerivatives
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finite real Hilbert-space coefficient can be put in the
Euclidean space of its matrix entries. Differentiating the coefficient
and applying its matrix both preserve the original operator. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℝ L]

def hilbertOperatorEntries (B : OrthonormalBasis ι ℝ L) :
    (L →L[ℝ] L) →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  ∑ i : ι × ι, ((innerSL ℝ (B i.1)).comp (ContinuousLinearMap.apply ℝ L (B i.2))).smulRight
    (EuclideanSpace.basisFun (ι × ι) ℝ i)

@[simp] theorem hilbertOperatorEntries_apply (B : OrthonormalBasis ι ℝ L)
    (A : L →L[ℝ] L) (ij : ι × ι) :
    hilbertOperatorEntries B A ij = B.repr (A (B ij.2)) ij.1 := by
  rw [B.repr_apply_apply]
  simp [hilbertOperatorEntries,EuclideanSpace.basisFun_apply,Pi.single_apply,smul_eq_mul,mul_ite,eq_comm]

def hilbertMatrixAction (B : OrthonormalBasis ι ℝ L) :
    EuclideanSpace ℝ (ι × ι) →L[ℝ] L →L[ℝ] L :=
  ∑ j : ι, ∑ i : ι, (EuclideanSpace.proj (i,j)).smulRight ((innerSL ℝ (B j)).smulRight (B i))

theorem hilbertMatrixAction_entries_apply (B : OrthonormalBasis ι ℝ L) (A : L →L[ℝ] L) (x : L) :
    hilbertMatrixAction B (hilbertOperatorEntries B A) x = A x := by
  calc
    _ = ∑ j : ι, B.repr x j • (∑ i : ι, B.repr (A (B j)) i • B i) := by
      simp only [hilbertMatrixAction,sum_apply,smulRight_apply,smul_apply,
        PiLp.proj_apply,hilbertOperatorEntries_apply,Finset.smul_sum,smul_smul,
        B.repr_apply_apply,innerSL_apply_apply,mul_comm]
    _ = ∑ j : ι, B.repr x j • A (B j) :=
      Finset.sum_congr rfl (fun j _ => congrArg (B.repr x j • ·) (B.sum_repr (A (B j))))
    _ = A (∑ j : ι, B.repr x j • B j) := by rw [map_sum]; simp only [map_smul]
    _ = A x := congrArg A (B.sum_repr x)

omit [DecidableEq ι] in
theorem orderedDerivative_hilbertOperatorEntries_on {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (B : OrthonormalBasis ι ℝ L)
    {O : Set X} (hO : IsOpen O) (l : List X) {A : X → L →L[ℝ] L}
    (hA : ContDiffOn ℝ ∞ A O) :
    EqOn (orderedDerivative l (hilbertOperatorEntries B ∘ A))
      (hilbertOperatorEntries B ∘ orderedDerivative l A) O :=
  orderedDerivative_map hO l (hilbertOperatorEntries B) hA

end ChaplyginBlowup
