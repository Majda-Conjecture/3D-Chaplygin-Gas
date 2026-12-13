import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.SpatialFriedrichs

/-! The error between smoothing a weak equation and applying the original operator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

namespace SymmetricSlabCoefficients

variable {T : ℝ}

def mollifierDefect (S : SymmetricSlabCoefficients T K) (n : ℕ)
    (W : Submodule ℝ L²) [CompleteSpace W] (t : ℝ) (ht : t ∈ Icc 0 T) (u f : L²) : L² :=
  let J := spatialMollifier n
  W.starProjection ((∑ i, spatialFriedrichsError n (axis i) (S.principalOperator t i)
    (S.differentiatedPrincipal t ht i) u) + (J (S.lower t u) - S.lower t (J u)) + (J f - f))

set_option maxHeartbeats 2700000 in
theorem mollifierDefect_eq (S : SymmetricSlabCoefficients T K) (n : ℕ)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (t : ℝ) (ht : t ∈ Icc 0 T) (u f : L²) :
    let P := W.starProjection
    let J := spatialMollifier n
    let D (i : Fin 3) := spatialMollifierDerivative n (axis i)
    (∑ i, (D i (P (S.principalOperator t i u)) - J (P (S.differentiatedPrincipal t ht i u)))) +
        J (P (S.lower t u)) + J (P f) -
      P ((∑ i, S.principalOperator t i (D i u)) + S.lower t (J u) + f) =
      S.mollifierDefect n W t ht u f := by
  intro P J D
  have hJ (z : L²) : J (P z) = P (J z) :=
    (spatialTranslationAverage_commute _ _ _ P hW z).symm
  have hD (i : Fin 3) (z : L²) : D i (P z) = P (D i z) :=
    (spatialMollifierDerivative_commute n (axis i) P hW z).symm
  simp only [hJ,hD,← map_sub,← map_add,← map_sum]
  change P ((∑ i, (D i (S.principalOperator t i u) - J (S.differentiatedPrincipal t ht i u))) +
    J (S.lower t u) + J f - ((∑ i, S.principalOperator t i (D i u)) + S.lower t (J u) + f)) = _
  unfold mollifierDefect
  congr 1
  have hSum : (∑ i, spatialFriedrichsError n (axis i) (S.principalOperator t i)
      (S.differentiatedPrincipal t ht i) u) =
      (∑ i, (D i (S.principalOperator t i u) - J (S.differentiatedPrincipal t ht i u))) -
        ∑ i, S.principalOperator t i (D i u) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold spatialFriedrichsError
    simp only [sub_apply,comp_apply]
    change D i (S.principalOperator t i u) - S.principalOperator t i (D i u) -
        J (S.differentiatedPrincipal t ht i u) = _
    abel
  rw [hSum]
  abel

set_option maxHeartbeats 3300000 in
theorem exists_mollifierDefect_bound (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t (ht : t ∈ Icc 0 T) (u f : L²),
      ‖S.mollifierDefect n W t ht u f‖ ≤ C * ‖u‖ + 2 * ‖f‖ := by
  choose C hC hBound using fun i : Fin 3 => exists_spatialFriedrichsError_bound (K := K) (axis i)
  let M := (∑ i, C i * S.derivativeBound i) + 2 * S.lowerBound
  refine ⟨M,add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hC i) (S.derivativeBoundNonneg i)) (mul_nonneg (by norm_num) S.lowerBoundNonneg),?_⟩
  intro n t ht u f
  let J := spatialMollifier (K := K) n
  have hJ (v : L²) : ‖J v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using J.le_of_opNorm_le (spatialMollifier_norm_le n) v
  let E (i : Fin 3) := spatialFriedrichsError n (axis i) (S.principalOperator t i)
    (S.differentiatedPrincipal t ht i)
  have hEb (i : Fin 3) : ‖E i u‖ ≤ (C i * S.derivativeBound i) * ‖u‖ :=
    (E i).le_of_opNorm_le (hBound i _ (S.principalMemLp t i) (S.principalSpatial t ht i) _
      (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i) n) u
  have hE : ‖∑ i, E i u‖ ≤ (∑ i, C i * S.derivativeBound i) * ‖u‖ := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hEb i)
  have hB (v : L²) : ‖S.lower t v‖ ≤ S.lowerBound * ‖v‖ :=
    (S.lower t).le_of_opNorm_le (S.lowerNorm t ht) v
  have hBC : ‖J (S.lower t u) - S.lower t (J u)‖ ≤ (2 * S.lowerBound) * ‖u‖ := calc
    _ ≤ ‖J (S.lower t u)‖ + ‖S.lower t (J u)‖ := norm_sub_le .. 
    _ ≤ S.lowerBound * ‖u‖ + S.lowerBound * ‖u‖ := add_le_add
      ((hJ _).trans (hB u)) ((hB (J u)).trans (mul_le_mul_of_nonneg_left (hJ u) S.lowerBoundNonneg))
    _ = _ := by ring
  change ‖W.starProjection ((∑ i, E i u) + (J (S.lower t u) - S.lower t (J u)) +
    (J f - f))‖ ≤ M * ‖u‖ + 2 * ‖f‖
  apply (W.norm_starProjection_apply_le _).trans
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_add_le _ _).trans ((add_le_add hE hBC).trans_eq (by simp only [M,add_mul]))
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (hJ f) _)

theorem tendsto_mollifierDefect_zero (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W] (t : ℝ) (ht : t ∈ Icc 0 T) (u f : L²) :
    Tendsto (fun n => S.mollifierDefect n W t ht u f) atTop (𝓝 0) := by
  have hE : Tendsto (fun n => ∑ i, spatialFriedrichsError n (axis i) (S.principalOperator t i)
      (S.differentiatedPrincipal t ht i) u) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,principalOperator,differentiatedPrincipal] using (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_spatialFriedrichsError_zero (S.principalMemLp t i) (S.principalSpatial t ht i)
        (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i) (axis i) u)
  have hB : Tendsto (fun n => spatialMollifier n (S.lower t u) -
      S.lower t (spatialMollifier n u)) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_def] using (spatialMollifier_tendsto (S.lower t u)).sub
      (((S.lower t).continuous.tendsto u).comp (spatialMollifier_tendsto u))
  have hF : Tendsto (fun n => spatialMollifier n f - f) atTop (𝓝 0) := by
    simpa only [sub_self] using (spatialMollifier_tendsto f).sub_const f
  have h := ((W.starProjection.continuous.tendsto _).comp ((hE.add hB).add hF))
  simpa only [mollifierDefect,Function.comp_def,add_zero,map_zero] using h

end SymmetricSlabCoefficients

end ChaplyginBlowup
