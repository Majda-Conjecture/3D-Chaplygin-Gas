import ChaplyginBlowup.SpatialWeakProduct

/-! Symmetric principal parts have an energy bound involving coefficient derivatives only. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem spatialCoefficientL2_symmetric {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space))
    (hSym : ∀ᵐ x ∂(volume : Measure Space), ∀ p q : K, ⟪p,A x q⟫ = ⟪A x p,q⟫)
    (u v : HilbertSpatialL2 K) :
    ⟪u,spatialCoefficientL2 hA v⟫ = ⟪spatialCoefficientL2 hA u,v⟫ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialCoefficientL2_ae hA u,spatialCoefficientL2_ae hA v,hSym] with x hu hv hS
  rw [hv,hu,hS]

/-- The exact integration by parts identity for one symmetric principal term. -/
theorem spatialCoefficient_principal_inner_eq {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hc : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hder : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hsym : ∀ᵐ x ∂(volume : Measure Space), ∀ p q : K, ⟪p,A x q⟫ = ⟪A x p,q⟫)
    {e : Space} {u w : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u w) :
    2 * ⟪u,spatialCoefficientL2 hA w⟫ =
      -⟪u,spatialCoefficientL2 (memLp_spatialCoefficientDerivative hc hder e) u⟫ := by
  have hp := hu.coefficient hA hc hD hder
  have hParts := hu.inner_parts hp
  rw [inner_add_right,real_inner_comm _ w,← spatialCoefficientL2_symmetric hA hsym] at hParts
  linarith only [hParts]

theorem spatialCoefficient_principal_inner_le {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hc : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hder : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hsym : ∀ᵐ x ∂(volume : Measure Space), ∀ p q : K, ⟪p,A x q⟫ = ⟪A x p,q⟫)
    {e : Space} {u w : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u w) :
    ⟪u,spatialCoefficientL2 hA w⟫ ≤ ((D * ‖e‖) / 2) * ‖u‖^2 := by
  let B := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hc hder e)
  have hB : ‖B‖ ≤ D * ‖e‖ :=
    spatialCoefficientL2_norm_le _ (mul_nonneg hD (norm_nonneg _))
      (Eventually.of_forall fun x => ((fderiv ℝ A x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hder x) (norm_nonneg _)))
  have hi : -⟪u,B u⟫ ≤ (D * ‖e‖) * ‖u‖^2 := calc
    _ ≤ |⟪u,B u⟫| := neg_le_abs _
    _ ≤ ‖u‖ * ‖B u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ((D * ‖e‖) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB u) (norm_nonneg _)
    _ = _ := by ring
  have h := spatialCoefficient_principal_inner_eq hA hc hD hder hsym hu
  change 2 * ⟪u,spatialCoefficientL2 hA w⟫ = -⟪u,B u⟫ at h
  linarith only [h,hi]

/-- Directional derivatives of the real symmetric principal matrices remain symmetric. -/
theorem spatialOperatorDerivative_symmetric {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {A : Space → K →L[ℝ] K} {x : Space}
    (hDiff : DifferentiableAt ℝ A x)
    (hSym : ∀ y u v, ⟪u,A y v⟫ = ⟪A y u,v⟫) (e : Space) (u v : K) :
    ⟪u,fderiv ℝ A x e v⟫ = ⟪fderiv ℝ A x e u,v⟫ := by
  let C (a b : K) : (K →L[ℝ] K) →L[ℝ] ℝ := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ K b)
  have hEq : (fun y => C u v (A y)) = fun y => C v u (A y) := by
    funext y
    exact (hSym y u v).trans (real_inner_comm _ _)
  have h := (C u v).hasFDerivAt.comp x hDiff.hasFDerivAt
  have hh := (C v u).hasFDerivAt.comp x hDiff.hasFDerivAt
  change HasFDerivAt (fun y => C u v (A y)) _ x at h
  rw [hEq] at h
  have he := congrArg (fun Q : Space →L[ℝ] ℝ => Q e) (h.unique hh)
  change ⟪u,fderiv ℝ A x e v⟫ = ⟪v,fderiv ℝ A x e u⟫ at he
  exact he.trans (real_inner_comm _ _)

end ChaplyginBlowup
