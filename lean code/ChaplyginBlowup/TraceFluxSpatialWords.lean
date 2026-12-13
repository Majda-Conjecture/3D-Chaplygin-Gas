import ChaplyginBlowup.TraceStrongTimeDerivativeAllWords
import ChaplyginBlowup.SpatialWeakProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The spatial words of the strong time rate are the derivatives of the
same source plus the divergence of the same flux. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem spatialTest_lineDeriv_swap (φ : SpatialTest K) (e d : Space) :
    TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) e (TestFunction.lineDerivCLM ℝ (k := ⊤) d φ) =
      TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) d (TestFunction.lineDerivCLM ℝ (k := ⊤) e φ) := by
  have hfinite (n : ℕ) : ContDiff ℝ n (φ : Space → K) := φ.contDiff.of_le (mod_cast le_top)
  have hφ := hfinite 2
  have hFun (a : Space) :
      (TestFunction.lineDerivCLM ℝ (k := ⊤) a φ : Space → K) = fun x => fderiv ℝ (φ : Space → K) x a := by
    funext x
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  apply DFunLike.ext
  intro x
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ : Space → K)) x :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have he (a b : Space) :
      TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) b (TestFunction.lineDerivCLM ℝ (k := ⊤) a φ) x =
        fderiv ℝ (fderiv ℝ (φ : Space → K)) x b a := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),hFun a,
      (hd.clm_apply (differentiableAt_const a)).lineDeriv_eq_fderiv,
      fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [he,he]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _

/-- Two weak spatial derivatives of the same field commute. -/
theorem IsSpatialWeakDerivative.mixed_eq {e d : Space} {u ue ud ued ude : HilbertSpatialL2 K}
    (he : IsSpatialWeakDerivative e u ue) (hd : IsSpatialWeakDerivative d u ud)
    (hde : IsSpatialWeakDerivative d ue ude) (hed : IsSpatialWeakDerivative e ud ued) :
    ued = ude := by
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_spatialTestL2 (K := K)).induction_on v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro φ
  rw [hed φ,hde φ,hd,he,spatialTest_lineDeriv_swap]

namespace Acoustic

open TimeSobolev Helmholtz

/-- The true source plus divergence rate has the corresponding spatial
weak derivatives, since both spatial directions differentiate the same flux. -/
theorem hasSpatialWeakDerivativesTo_traceFluxRate {n : ℕ}
    (B : List Space → ScalarL2) (A : List Space → HilbertSpatialL2 Space)
    (hB : HasSpatialWeakDerivativesTo n B) (hA : HasSpatialWeakDerivativesTo (n+1) A) :
    HasSpatialWeakDerivativesTo n (fun w => B w+∑ i : Fin 3, spatialComponent i (A (axis i::w))) := by
  intro w e hw
  apply (hB w e hw).add
  have hTerm (i : Fin 3) : IsSpatialWeakDerivative e (spatialComponent i (A (axis i::w)))
      (spatialComponent i (A (axis i::e::w))) := by
    have h₂ := hA (axis i::w) e (by simp; omega)
    have hSwap : A (e::axis i::w) = A (axis i::e::w) :=
      IsSpatialWeakDerivative.mixed_eq (hA w (axis i) (by omega)) (hA w e (by omega))
        (hA (axis i::w) e (by simp; omega)) (hA (e::w) (axis i) (by simp; omega)) |>.symm
    rw [hSwap] at h₂
    exact h₂.compLpL (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  classical
  change IsSpatialWeakDerivative e (∑ i ∈ Finset.univ, spatialComponent i (A (axis i::w)))
    (∑ i ∈ Finset.univ, spatialComponent i (A (axis i::e::w)))
  induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
  | empty => simp [IsSpatialWeakDerivative]
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hTerm i).add ih

end Acoustic
end ChaplyginBlowup
