import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.SpatialGradientAssembly
import ChaplyginBlowup.TimeSobolevTrace

/-! The coordinate-word estimates and the arbitrarily directed weak
spatial derivatives refer to the same field. Expand each direction in
the existing orthonormal coordinate basis. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup

local notation "Word" => List (Fin 3)

private def prefixCoordinateJet {E : Type*} [AddCommMonoid E] [Module ℝ E] (i : Fin 3) :
    (Word → E) →ₗ[ℝ] (Word → E) where
  toFun U l := U (i::l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateJetEvaluation {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    List Space → (Word → E) →ₗ[ℝ] E
  | [] => LinearMap.proj []
  | e::l => ∑ i : Fin 3, e i • (coordinateJetEvaluation l).comp (prefixCoordinateJet i)

@[simp] theorem coordinateJetEvaluation_nil {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : Word → E) : coordinateJetEvaluation [] U = U [] := rfl

theorem coordinateJetEvaluation_cons {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : Word → E) (e : Space) (l : List Space) :
    coordinateJetEvaluation (e::l) U = ∑ i : Fin 3, e i • coordinateJetEvaluation l (fun j => U (i::j)) := by
  change (∑ i : Fin 3, e i • (coordinateJetEvaluation l).comp (prefixCoordinateJet i)) U = _
  rw [LinearMap.sum_apply] <;> rfl

@[simp] theorem coordinateJetEvaluation_map_axis {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (l : Word) (U : Word → E) :
    coordinateJetEvaluation (l.map axis) U = U l := by
  induction l generalizing U with
  | nil => rfl
  | cons i l ih =>
    simp [List.map_cons,coordinateJetEvaluation_cons,ih,axis,PiLp.single_apply,ite_smul,
      Finset.sum_ite_eq']

private theorem lineDerivCLM_axis_sum {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (φ : SpatialTest K) (e : Space) :
    (TestFunction.lineDerivCLM ℝ e φ : SpatialTest K) =
      ∑ i : Fin 3, e i • (TestFunction.lineDerivCLM ℝ (axis i) φ : SpatialTest K) := by
  have h (d : Space) (x : Space) :
      (TestFunction.lineDerivCLM ℝ d φ : SpatialTest K) x = fderiv ℝ (φ : Space → K) x d := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  apply DFunLike.ext
  intro x
  have he : e = ∑ i : Fin 3, e i • axis i := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e).symm
  calc
    _ = fderiv ℝ (φ : Space → K) x e := h e x
    _ = fderiv ℝ (φ : Space → K) x (∑ i : Fin 3, e i • axis i) :=
      congrArg (fderiv ℝ (φ : Space → K) x) he
    _ = _ := by simp only [map_sum,map_smul,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,
      Pi.smul_apply,h]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K

private theorem IsSpatialWeakDerivative.const_smul_word {e : Space} {u du : L²}
    (h : IsSpatialWeakDerivative e u du) (c : ℝ) :
    IsSpatialWeakDerivative e (c • u) (c • du) := by
  intro φ
  simp only [real_inner_smul_left,h φ,mul_neg,neg_mul]

private theorem IsSpatialWeakDerivative.finsetSum_word {ι : Type*} {e : Space} {s : Finset ι}
    {u du : ι → L²} (h : ∀ i ∈ s, IsSpatialWeakDerivative e (u i) (du i)) :
    IsSpatialWeakDerivative e (∑ i ∈ s, u i) (∑ i ∈ s, du i) := by
  intro φ
  rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi φ)

theorem spatialWeakDerivative_of_axis_family {u : L²} (D : Fin 3 → L²)
    (hD : ∀ i, IsSpatialWeakDerivative (axis i) u (D i)) (e : Space) :
    IsSpatialWeakDerivative e u (∑ i : Fin 3, e i • D i) := by
  intro φ
  rw [lineDerivCLM_axis_sum,map_sum,inner_sum,sum_inner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,hD i φ,mul_neg,neg_mul]

private theorem coordinateJetEvaluation_preservesDerivative {e : Space}
    (U V : Word → L²) (h : ∀ l, IsSpatialWeakDerivative e (U l) (V l)) :
    ∀ l, IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation l V) := by
  intro l
  induction l generalizing U V with
  | nil => exact h []
  | cons d l ih =>
    rw [coordinateJetEvaluation_cons,coordinateJetEvaluation_cons]
    exact IsSpatialWeakDerivative.finsetSum_word (fun i _ =>
      (ih (fun j => U (i::j)) (fun j => V (i::j)) (fun j => h (i::j))).const_smul_word (d i))

theorem coordinateJetEvaluation_weakDerivative (U : Word → L²)
    (hU : ∀ l i, IsSpatialWeakDerivative (axis i) (U l) (U (i::l))) (l : List Space) (e : Space) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation (e::l) U) := by
  have h := coordinateJetEvaluation_preservesDerivative U (fun j => ∑ i : Fin 3, e i • U (i::j))
    (fun j => spatialWeakDerivative_of_axis_family (fun i => U (i::j)) (hU j) e) l
  rw [coordinateJetEvaluation_cons]
  have he : (fun j => ∑ i : Fin 3, e i • U (i::j)) =
      ∑ i : Fin 3, e i • (fun j => U (i::j)) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
  rw [he,map_sum] at h
  simpa only [map_smul] using h

open TimeSobolev in
theorem coordinateJetEvaluation_trace_apply {T : ℝ} (U : Word → Trace T L²)
    (l : List Space) (t : Icc (0:ℝ) T) :
    coordinateJetEvaluation l U t = coordinateJetEvaluation l (fun j => U j t) := by
  induction l generalizing U with
  | nil => rfl
  | cons e l ih =>
    simp only [coordinateJetEvaluation_cons]
    change (ContinuousMap.evalCLM ℝ t) (∑ i : Fin 3, e i • coordinateJetEvaluation l (fun j => U (i::j))) = _
    rw [map_sum]
    simp only [map_smul,ContinuousMap.evalCLM_apply,ih]

end ChaplyginBlowup
