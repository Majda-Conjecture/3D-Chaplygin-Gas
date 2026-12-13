import ChaplyginBlowup.GramTransport

/-! The projected momentum yields the velocity equation in the moving range. -/

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem gramProjection_norm_le (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U)) (f : F) :
    ‖gramProjection U f‖ ≤ ‖f‖ := by
  have h := norm_sub_le f (f - (2 : ℝ) • gramProjection U f)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    gramProjection_reflection_norm U hU f] at h
  linarith only [h]

theorem gramVelocityMap_remainder (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U))
    (q : E) (G : F) :
    gramVelocityMap U (U.adjoint (U q - G)) = U q - gramProjection U G := by
  have he (g : F) : gramVelocityMap U (U.adjoint g) = gramProjection U g := rfl
  rw [map_sub, map_sub, he, he, gramProjection_eq_self_of_range U hU]

theorem gramProjection_idempotent (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U)) (f : F) :
    gramProjection U (gramProjection U f) = gramProjection U f := by
  nth_rw 1 [gramProjection_apply U f]
  exact (gramProjection_eq_self_of_range U hU _).trans (gramProjection_apply U f).symm

/-- When the image evolves by the given drift, the derivative of the
Gram reconstruction splits into the drift and one orthogonal projection. -/
theorem gramVelocity_derivative_from_projection (U : E →L[ℝ] F) (D : F →L[ℝ] F)
    (p : E) (f : F) :
    let U' := D.comp U
    let G' := U'.adjoint.comp U + U.adjoint.comp U'
    let R := Ring.inverse (gramOperator U)
    let z := gramVelocityMap U p
    (U'.comp R - U.comp (R * G' * R)) p + gramVelocityMap U (U.adjoint f) =
      D z + gramProjection U (f - D.adjoint z - D z) := by
  intro U' G' R z
  dsimp only [U', G', z, gramVelocityMap, gramProjection]
  simp only [sub_apply, comp_apply, mul_apply_eq_comp, adjoint_comp, add_apply, map_sub, map_add, R]
  abel

/-- The original (I-2P) term appears after replacing the two-source
momentum by the part of the velocity in the actual moving range. -/
theorem gramVelocity_reflected_forcing (U : E →L[ℝ] F) (A Γ B : F →L[ℝ] F)
    (hΓ : Γ.adjoint = Γ) (q : E) (G₀ G₁ : F) :
    let P := gramProjection U
    let u := U q
    let s := P G₁
    let g := G₁ - s
    let z := u - s
    let D := A - Γ
    let f := G₀ - A.adjoint G₁ - (A - A.adjoint - B) u
    D z + P (f - D.adjoint z - D z) =
      P (G₀ - A.adjoint g - (A - B) s) + (D z - (2 : ℝ) • P (D z)) + P (B z) := by
  intro P u s g z D f
  have hAdj : (A - Γ).adjoint = A.adjoint - Γ := by
    rw [map_sub, hΓ]
  dsimp only [f, D, z, g]
  simp only [hAdj, sub_apply, map_sub, two_smul]
  abel

end ChaplyginBlowup.Variational
