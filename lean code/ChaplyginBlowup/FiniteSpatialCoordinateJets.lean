import ChaplyginBlowup.SpatialWeakCoordinateWords
import ChaplyginBlowup.TimeSobolevTrace

/-! Evaluate the finite coordinate Sobolev family in arbitrary spatial
directions. The same evaluation works in continuous traces and in
square-integrable time slices. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

private theorem coordinateJetEvaluation_weakPair {e : Space} (U V : Word → L²)
    (l : List Space) (h : ∀ j : Word, j.length = l.length → IsSpatialWeakDerivative e (U j) (V j)) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation l V) := by
  induction l generalizing U V with
  | nil => simpa only [coordinateJetEvaluation_nil] using h [] rfl
  | cons d l ih =>
    rw [coordinateJetEvaluation_cons,coordinateJetEvaluation_cons]
    intro φ
    rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hD := ih (fun j => U (i::j)) (fun j => V (i::j)) (fun j hj =>
      h (i::j) (by simp only [List.length_cons,hj]))
    simp only [real_inner_smul_left,hD φ,mul_neg,neg_mul]

theorem coordinateJetEvaluation_finiteWeakDerivative {N : ℕ} (U : Word → L²)
    (hU : ∀ (l : Word), l.length < N → ∀ i, IsSpatialWeakDerivative (axis i) (U l) (U (i::l)))
    (l : List Space) (hl : l.length < N) (e : Space) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation l U) (coordinateJetEvaluation (e::l) U) := by
  have h := coordinateJetEvaluation_weakPair U (fun j => ∑ i : Fin 3, e i • U (i::j)) l
    (fun j hj => spatialWeakDerivative_of_axis_family (fun i => U (i::j)) (hU j (by rwa [hj])) e)
  rw [coordinateJetEvaluation_cons]
  have hSum : (fun j => ∑ i : Fin 3, e i • U (i::j)) = ∑ i : Fin 3, e i • (fun j => U (i::j)) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
  rw [hSum,map_sum] at h
  simpa only [map_smul] using h

theorem coordinateJetEvaluation_timeL2_ae {T : ℝ} (U : Word → TimeL2 T L²) (l : List Space) :
    ∀ᵐ t ∂timeMeasure T, coordinateJetEvaluation l U t = coordinateJetEvaluation l (fun j => U j t) := by
  induction l generalizing U with
  | nil => simp
  | cons e l ih =>
    let W (i : Fin 3) := coordinateJetEvaluation l (fun j => U (i::j))
    let V (i : Fin 3) := e i • W i
    have hV : ∀ᵐ t ∂timeMeasure T, ∀ i, V i t = e i • coordinateJetEvaluation l (fun j => U (i::j) t) := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [Lp.coeFn_smul (e i) (W i),ih (fun j => U (i::j))] with t ht he
      change V i t = e i • W i t at ht
      rw [ht,show W i t = _ from he]
    simp only [coordinateJetEvaluation_cons]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ V,hV] with t ht h
    rw [show (∑ i,V i) t = ∑ i,V i t from ht]
    exact Finset.sum_congr rfl fun i _ => h i

theorem coordinateJetEvaluation_timeL2_finiteWeakDerivative {T : ℝ} {N : ℕ}
    (U : Word → TimeL2 T L²)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ (l : Word), l.length < N →
      ∀ i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t))
    (l : List Space) (hl : l.length < N) (e : Space) :
    ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e
      (coordinateJetEvaluation l U t) (coordinateJetEvaluation (e::l) U t) := by
  filter_upwards [hU,coordinateJetEvaluation_timeL2_ae U l,coordinateJetEvaluation_timeL2_ae U (e::l)]
    with t h ht hs
  rw [ht,hs]
  exact coordinateJetEvaluation_finiteWeakDerivative (fun j => U j t) h l hl e

end ChaplyginBlowup
