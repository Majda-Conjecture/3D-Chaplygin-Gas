import ChaplyginBlowup.OrderedJetProduct

/-! Leibniz's rule for the entire family of actual ordered weak derivatives.
The principal term stays separate from the differentiated coefficients. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup

theorem opNorm_le_sum_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Space →L[ℝ] E) :
    ‖K‖ ≤ ∑ i : Fin 3, ‖K (axis i)‖ := by
  apply opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : (∑ i : Fin 3, x i • axis i) = x := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hK : K x = ∑ i : Fin 3, x i • K (axis i) := by
    conv_lhs => rw [← hx]
    simp only [map_sum,map_smul]
  rw [hK,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_comm ‖x i‖]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _))

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

def spatialWeakOrderedProduct (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) (l : List Space) : L² :=
  orderedJetProduct B u l

omit [CompleteSpace K] in
theorem spatialWeakOrderedProduct_eq (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) (l : List Space) :
    spatialWeakOrderedProduct B u l = B [] (u l) + spatialWeakCommutator B u l :=
  sum_derivativePartitions_principalTerm l (fun j k => B j (u k))

omit [CompleteSpace K] in
@[simp] theorem spatialWeakOrderedProduct_nil (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) : spatialWeakOrderedProduct B u [] = B [] (u []) := by
  exact orderedJetProduct_nil B u

theorem spatialWeakOrderedProduct_hasDerivative (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) (l : List Space) (e : Space)
    (h : ∀ j k, k.length ≤ l.length →
      IsSpatialWeakDerivative e (B j (u k)) (B j (u (e::k)) + B (e::j) (u k))) :
    IsSpatialWeakDerivative e (spatialWeakOrderedProduct B u l)
      (spatialWeakOrderedProduct B u (e::l)) := by
  apply orderedJetProduct_weakDerivative B u l e e
  intro p hp
  rw [add_comm]
  exact h p.1 p.2 (by have hLen := derivativePartitions_length hp; omega)

/-- A chosen representative of the first derivative gives the same
operator as the one produced by the weak product theorem. -/
theorem IsSpatialWeakDerivative.coefficient_of_successor
    {A C : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hC : MemLp C ∞ (volume : Measure Space))
    (hAc : ContDiff ℝ 1 A) {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    {e : Space} (hDiff : C = fun x => fderiv ℝ A x e)
    {u v : L²} (hu : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (spatialCoefficientL2 hA u)
      (spatialCoefficientL2 hA v+spatialCoefficientL2 hC u) := by
  have hb := hu.coefficient hA hAc hD hBound
  have hMul : spatialCoefficientL2 hC = spatialCoefficientL2 (memLp_spatialCoefficientDerivative hAc hBound e) := by
    ext w : 1
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae hC w,
      spatialCoefficientL2_ae (memLp_spatialCoefficientDerivative hAc hBound e) w]
      with x ha hb
    rw [ha,hb,congrFun hDiff x]
  rw [hMul]
  exact hb

theorem spatialWeakOrderedProduct_hasDerivativesTo
    (A : List Space → Space → K →L[ℝ] K)
    (hA : ∀ l, MemLp (A l) ∞ (volume : Measure Space))
    (hAc : ∀ l, ContDiff ℝ 1 (A l)) (D : List Space → ℝ) (hD : ∀ l, 0 ≤ D l)
    (hBound : ∀ l x, ‖fderiv ℝ (A l) x‖ ≤ D l)
    (hAderiv : ∀ l e, A (e::l) = fun x => fderiv ℝ (A l) x e)
    {m : ℕ} {u : List Space → L²} (hu : HasSpatialWeakDerivativesTo m u) :
    HasSpatialWeakDerivativesTo m (spatialWeakOrderedProduct (fun l => spatialCoefficientL2 (hA l)) u) := by
  intro l e hl
  apply spatialWeakOrderedProduct_hasDerivative
  intro j k hk
  exact (hu k e (hk.trans_lt hl)).coefficient_of_successor (hA j) (hA (e::j))
    (hAc j) (hD j) (hBound j) (hAderiv j e)

end ChaplyginBlowup
