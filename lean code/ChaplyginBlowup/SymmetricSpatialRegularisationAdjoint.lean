import ChaplyginBlowup.SymmetricSpatialRegularisation
import ChaplyginBlowup.ProjectedSpatialMollifier

/-! The distributional adjoint of the regularised symmetric system. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 2600000 in
theorem spatialRegularisedGenerator_inner_eq (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {A : Fin 3 → Space → K →L[ℝ] K} (hm : ∀ i, MemLp (A i) ∞ (volume : Measure Space))
    (hA : ∀ i, ContDiff ℝ 1 (A i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i) (hAD : ∀ i x, ‖fderiv ℝ (A i) x‖ ≤ D i)
    (hS : ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A i x v⟫ = ⟪A i x u,v⟫)
    (B : L² →L[ℝ] L²) (u φ : L²) :
    let P := W.starProjection
    let J := (spatialMollifier n).comp P
    let M (i : Fin 3) := spatialCoefficientL2 (hm i)
    let C (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative (hA i) (hAD i) (axis i))
    ⟪spatialRegularisedGenerator n W M B u,φ⟫ =
      ⟪u,J (-(∑ i, ((M i) (spatialMollifierDerivative n (axis i) (P φ)) + C i (J φ))) + B.adjoint (J φ))⟫ := by
  intro P J M C
  have hJ : ∀ x : L², P (spatialMollifier n x) = spatialMollifier n (P x) :=
    spatialTranslationAverage_commute _ _ _ P hW
  have hMove (x y : L²) : ⟪J x,y⟫ = ⟪x,J y⟫ := by
    change ⟪spatialMollifier n (P x),y⟫ = ⟪x,spatialMollifier n (P y)⟫
    rw [← spatialMollifier_inner n (P x) y,
      W.inner_starProjection_left_eq_right,hJ y]
  change ⟪J ((∑ i, M i (spatialMollifierDerivative n (axis i) (P u))) + B (J u)),φ⟫ = _
  rw [hMove _ φ,← hMove u _,inner_add_left,sum_inner,inner_add_right,inner_neg_right,inner_sum,adjoint_inner_right]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hU := spatialMollifier_hasWeakDerivative n (axis i) (P u)
  have hΦ := spatialMollifier_hasWeakDerivative n (axis i) (P φ)
  have hPart := hU.inner_parts (hΦ.coefficient (hm i) (hA i) (hD i) (hAD i))
  change ⟪spatialMollifierDerivative n (axis i) (P u),M i (J φ)⟫ =
    -⟪J u, M i (spatialMollifierDerivative n (axis i) (P φ)) + C i (J φ)⟫ at hPart
  rw [spatialCoefficientL2_symmetric (hm i) (hS i)] at hPart
  exact hPart

set_option maxHeartbeats 2300000 in
theorem spatialRegularisedGenerator_adjoint_eq (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {A : Fin 3 → Space → K →L[ℝ] K} (hm : ∀ i, MemLp (A i) ∞ (volume : Measure Space))
    (hA : ∀ i, ContDiff ℝ 1 (A i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i) (hAD : ∀ i x, ‖fderiv ℝ (A i) x‖ ≤ D i)
    (hS : ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A i x v⟫ = ⟪A i x u,v⟫)
    (B : L² →L[ℝ] L²) (φ : L²) :
    let P := W.starProjection
    let J := (spatialMollifier n).comp P
    let M (i : Fin 3) := spatialCoefficientL2 (hm i)
    let C (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative (hA i) (hAD i) (axis i))
    (spatialRegularisedGenerator n W M B).adjoint φ =
      J (-(∑ i, (M i (spatialMollifierDerivative n (axis i) (P φ)) + C i (J φ))) + B.adjoint (J φ)) := by
  intro P J M C
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right]
  exact spatialRegularisedGenerator_inner_eq n W hW hm hA hD hAD hS B u φ

set_option maxHeartbeats 2700000 in
/-- Strong convergence of the adjoint tested on a genuine fixed spatial
Sobolev field. No derivative of the approximate solution is used here. -/
theorem tendsto_spatialRegularisedGenerator_adjoint (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {A : Fin 3 → Space → K →L[ℝ] K} (hm : ∀ i, MemLp (A i) ∞ (volume : Measure Space))
    (hA : ∀ i, ContDiff ℝ 1 (A i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i) (hAD : ∀ i x, ‖fderiv ℝ (A i) x‖ ≤ D i)
    (hS : ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A i x v⟫ = ⟪A i x u,v⟫)
    (B : L² →L[ℝ] L²) {φ : L²} (hφ : φ ∈ W) (gradφ : Fin 3 → L²)
    (hgrad : ∀ i, IsSpatialWeakDerivative (axis i) φ (gradφ i)) :
    let M (i : Fin 3) := spatialCoefficientL2 (hm i)
    let C (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative (hA i) (hAD i) (axis i))
    Tendsto (fun n => (spatialRegularisedGenerator n W M B).adjoint φ) atTop
      (𝓝 (W.starProjection (-(∑ i, (M i (gradφ i) + C i φ)) + B.adjoint φ))) := by
  intro M C
  let P := W.starProjection
  let J (n : ℕ) := (spatialMollifier n).comp P
  have hφP : P φ = φ := W.starProjection_eq_self_iff.2 hφ
  have hJφ : Tendsto (fun n => J n φ) atTop (𝓝 φ) := by
    simpa only [J,comp_apply,hφP] using spatialMollifier_tendsto φ
  have hDφ (i : Fin 3) : Tendsto
      (fun n => spatialMollifierDerivative n (axis i) (P φ)) atTop (𝓝 (gradφ i)) := by
    simpa only [hφP,spatialMollifierDerivative_eq_of_weakDerivative _ (hgrad i)] using
      spatialMollifier_tendsto (gradφ i)
  let v (n : ℕ) := -(∑ i, (M i (spatialMollifierDerivative n (axis i) (P φ)) + C i (J n φ))) + B.adjoint (J n φ)
  let v₀ := -(∑ i, (M i (gradφ i) + C i φ)) + B.adjoint φ
  have hv : Tendsto v atTop (𝓝 v₀) := by
    apply Tendsto.add (Tendsto.neg ?_) ((B.adjoint.continuous.tendsto _).comp hJφ)
    refine tendsto_finsetSum (f := fun i n =>
      M i (spatialMollifierDerivative n (axis i) (P φ)) + C i (J n φ)) Finset.univ ?_
    intro i _
    exact ((M i).continuous.tendsto _ |>.comp (hDφ i)).add
      (((C i).continuous.tendsto _).comp hJφ)
  have hlim : Tendsto (fun n => J n (v n)) atTop (𝓝 (P v₀)) :=
    tendsto_projectedSpatialMollifier_of_tendsto W hv
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  exact (spatialRegularisedGenerator_adjoint_eq n W hW hm hA hD hAD hS B φ).symm

set_option maxHeartbeats 3200000 in
/-- The approximating adjoint on one fixed Sobolev test is bounded
independently of the regularisation scale. -/
theorem spatialRegularisedGenerator_adjoint_norm_le (n : ℕ)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {A : Fin 3 → Space → K →L[ℝ] K} (hm : ∀ i, MemLp (A i) ∞ (volume : Measure Space))
    (hA : ∀ i, ContDiff ℝ 1 (A i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i) (hAD : ∀ i x, ‖fderiv ℝ (A i) x‖ ≤ D i)
    (hS : ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A i x v⟫ = ⟪A i x u,v⟫)
    (B : L² →L[ℝ] L²) {b : ℝ} (hB : ‖B‖ ≤ b) {a : Fin 3 → ℝ}
    (ha : ∀ i, ‖spatialCoefficientL2 (hm i)‖ ≤ a i)
    {φ : L²} (hφ : φ ∈ W) (gradφ : Fin 3 → L²)
    (hgrad : ∀ i, IsSpatialWeakDerivative (axis i) φ (gradφ i)) :
    ‖(spatialRegularisedGenerator n W (fun i => spatialCoefficientL2 (hm i)) B).adjoint φ‖ ≤
      (∑ i, (a i * ‖gradφ i‖ + (D i * ‖axis i‖) * ‖φ‖)) + b * ‖φ‖ := by
  let P := W.starProjection
  let J := (spatialMollifier n).comp P
  let M (i : Fin 3) := spatialCoefficientL2 (hm i)
  let C (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative (hA i) (hAD i) (axis i))
  have hJ (z : L²) : ‖J z‖ ≤ ‖z‖ := projectedSpatialMollifier_norm_apply_le n W z
  have hP : P φ = φ := W.starProjection_eq_self_iff.2 hφ
  have hC (i : Fin 3) : ‖C i‖ ≤ D i * ‖axis i‖ :=
    spatialCoefficientL2_norm_le _ (mul_nonneg (hD i) (norm_nonneg _))
      (Eventually.of_forall fun x => ((fderiv ℝ (A i) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hAD i x) (norm_nonneg _)))
  have hMain (i : Fin 3) :
      ‖M i (spatialMollifier n (gradφ i)) + C i (J φ)‖ ≤
        a i * ‖gradφ i‖ + (D i * ‖axis i‖) * ‖φ‖ := by
    have ha₀ := (norm_nonneg (M i)).trans (ha i)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((M i).le_of_opNorm_le (ha i) _).trans
        (mul_le_mul_of_nonneg_left (spatialMollifier_norm_apply_le n (gradφ i)) ha₀)
    · exact ((C i).le_of_opNorm_le (hC i) _).trans
        (mul_le_mul_of_nonneg_left (hJ φ) (mul_nonneg (hD i) (norm_nonneg _)))
  have hLow : ‖B.adjoint (J φ)‖ ≤ b * ‖φ‖ :=
    (B.adjoint.le_of_opNorm_le (by simpa only [adjoint.norm_map] using hB) _).trans
      (mul_le_mul_of_nonneg_left (hJ φ) ((norm_nonneg B).trans hB))
  rw [spatialRegularisedGenerator_adjoint_eq n W hW hm hA hD hAD hS B φ]
  change ‖J (-(∑ i, (M i (spatialMollifierDerivative n (axis i) (P φ)) + C i (J φ))) + B.adjoint (J φ))‖ ≤ _
  have hDφ (i : Fin 3) :
      spatialMollifierDerivative n (axis i) (P φ) = spatialMollifier n (gradφ i) := by
    rw [hP,spatialMollifierDerivative_eq_of_weakDerivative n (hgrad i)]
  simp only [hDφ]
  apply (hJ _).trans
  refine (norm_add_le _ _).trans (add_le_add ?_ hLow)
  rw [norm_neg]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hMain i)

end ChaplyginBlowup
