import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.SpatialMollifierAdjoint

/-! The exact weak adjoint on a regularized test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem projectedMollifier_inner (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (u v : L²) :
    ⟪u,spatialMollifier n (W.starProjection v)⟫ = ⟪spatialMollifier n (W.starProjection u),v⟫ := by
  have h := spatialTranslationAverage_commute (spatialSmoothingKernel n)
    (spatialSmoothingKernel_smooth n).continuous (spatialSmoothingKernel_compact n) W.starProjection hW u
  change W.starProjection (spatialMollifier n u) = spatialMollifier n (W.starProjection u) at h
  rw [spatialMollifier_inner,← W.inner_starProjection_left_eq_right,h]

theorem projectedMollifierDerivative_inner (n : ℕ) (e : Space) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (u v : L²) :
    ⟪spatialMollifierDerivative n e (W.starProjection u),v⟫ =
      -⟪u,spatialMollifierDerivative n e (W.starProjection v)⟫ := by
  rw [spatialMollifierDerivative_inner,W.inner_starProjection_left_eq_right,
    spatialMollifierDerivative_commute n e W.starProjection hW]

set_option maxHeartbeats 3000000 in
theorem SymmetricSlabCoefficients.onMollifiedTest_inner {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {t : ℝ} (ht : t ∈ Icc 0 T) {u : L²} (hu : u ∈ W) (v : L²) :
    let J := (spatialMollifier n).comp W.starProjection
    let P (i : Fin 3) := (spatialMollifierDerivative n (axis i)).comp W.starProjection
    ⟪u,S.onSobolevTest W t (J v) (fun i => P i v)⟫ =
      ⟪(∑ i, (P i (S.principalOperator t i u) - J (S.differentiatedPrincipal t ht i u))) +
        J (S.lower t u),v⟫ := by
  intro J P
  rw [SymmetricSlabCoefficients.onSobolevTest,dif_pos ht,← W.inner_starProjection_left_eq_right,
    W.starProjection_eq_self_iff.2 hu,inner_add_right,inner_neg_right,inner_sum,inner_add_left,sum_inner]
  have hLow : ⟪u,(S.lower t).adjoint (J v)⟫ = ⟪J (S.lower t u),v⟫ := by
    rw [adjoint_inner_right]
    exact projectedMollifier_inner n W hW _ _
  rw [hLow,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let M := S.principalOperator t i
  let C := S.differentiatedPrincipal t ht i
  have hM (x y : L²) : ⟪x,M y⟫ = ⟪M x,y⟫ :=
    spatialCoefficientL2_symmetric (S.principalMemLp t i)
      (Eventually.of_forall (S.principalSymmetric t ht i)) x y
  have hC (x y : L²) : ⟪x,C y⟫ = ⟪C x,y⟫ := by
    apply spatialCoefficientL2_symmetric
    apply Eventually.of_forall
    intro a b c
    exact spatialOperatorDerivative_symmetric
      ((S.principalSpatial t ht i).differentiable (by norm_num) a)
      (S.principalSymmetric t ht i) (axis i) b c
  change -(⟪u,M (P i v) + C (J v)⟫) = ⟪P i (M u) - J (C u),v⟫
  rw [inner_add_right,inner_sub_left,hM,hC]
  have hQ : ⟪P i (M u),v⟫ = -⟪M u,P i v⟫ :=
    projectedMollifierDerivative_inner n (axis i) W hW _ _
  have hJ : ⟪C u,J v⟫ = ⟪J (C u),v⟫ :=
    projectedMollifier_inner n W hW _ _
  rw [hQ,← hJ]
  ring

theorem SymmetricSlabCoefficients.onSobolevTest_smul {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : ℝ) (φ : L²) (dφ : Fin 3 → L²) :
    S.onSobolevTest W t (a • φ) (fun i => a • dφ i) = a • S.onSobolevTest W t φ dφ := by
  simp only [SymmetricSlabCoefficients.onSobolevTest,dif_pos ht,map_smul,← smul_add,← Finset.smul_sum,← smul_neg]

end ChaplyginBlowup
