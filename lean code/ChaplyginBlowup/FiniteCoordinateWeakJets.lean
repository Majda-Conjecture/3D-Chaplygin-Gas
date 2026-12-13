import ChaplyginBlowup.SpatialWeakCoordinateWords
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.SpatialWeakCommutator

/-! Recover arbitrarily directed weak derivatives of a finite order
from coordinate words. The time-slice hypothesis can then be imposed on
one full-measure set using only the countable coordinate family. -/

noncomputable section

open Set Finset MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem coordinateJetEvaluation_preserves_finiteDerivative {e : Space}
    (l : List Space) (U V : List (Fin 3) → HilbertSpatialL2 K)
    (h : ∀ j, j.length = l.length → IsSpatialWeakDerivative e (U j) (V j)) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation l V) := by
  induction l generalizing U V with
  | nil => exact h [] rfl
  | cons d l ih =>
    have hD (i : Fin 3) : IsSpatialWeakDerivative e
        (coordinateJetEvaluation l (fun j => U (i::j)))
        (coordinateJetEvaluation l (fun j => V (i::j))) :=
      ih _ _ (fun j hj => h (i::j) (by simp only [List.length_cons,hj]))
    intro φ
    rw [coordinateJetEvaluation_cons,coordinateJetEvaluation_cons,sum_inner,sum_inner,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [real_inner_smul_left,hD i φ,mul_neg]

theorem coordinateJetEvaluation_weakDerivative_of_length
    (U : List (Fin 3) → HilbertSpatialL2 K) (l : List Space) (e : Space)
    (hU : ∀ j, j.length = l.length → ∀ i, IsSpatialWeakDerivative (axis i) (U j) (U (i::j))) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation (e::l) U) := by
  have h := coordinateJetEvaluation_preserves_finiteDerivative l U (fun j => ∑ i : Fin 3, e i • U (i::j))
    (fun j hj => spatialWeakDerivative_of_axis_family (fun i => U (i::j)) (hU j hj) e)
  rw [coordinateJetEvaluation_cons]
  have he : (fun j => ∑ i : Fin 3, e i • U (i::j)) =
      ∑ i : Fin 3, e i • (fun j => U (i::j)) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
  rw [he,map_sum] at h
  simpa only [map_smul] using h

namespace TimeSobolev

theorem ae_coordinateWord_weakDerivative_slices {T : ℝ} {n : ℕ}
    {u : List Space → HilbertSpatialL2 (TimeL2 T Space)} (hu : HasSpatialWeakDerivativesTo n u) :
    ∀ᵐ t ∂timeMeasure T, ∀ l : List (Fin 3), l.length < n → ∀ i : Fin 3,
      IsSpatialWeakDerivative (axis i) ((slabSpatialSlices T).symm (u (l.map axis)) t)
        ((slabSpatialSlices T).symm (u ((i::l).map axis)) t) := by
  apply ae_all_iff.mpr
  intro l
  by_cases hl : l.length < n
  · have hAll : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin 3,
        IsSpatialWeakDerivative (axis i) ((slabSpatialSlices T).symm (u (l.map axis)) t)
          ((slabSpatialSlices T).symm (u ((i::l).map axis)) t) := by
      apply ae_all_iff.mpr
      intro i
      apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
      simpa only [LinearIsometryEquiv.apply_symm_apply,List.map_cons] using
        hu (l.map axis) (axis i) (by simpa only [List.length_map] using hl)
    exact hAll.mono (fun _ ht _ => ht)
  · exact Filter.Eventually.of_forall (fun _ h => (hl h).elim)

end TimeSobolev

end ChaplyginBlowup
