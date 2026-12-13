import ChaplyginBlowup.Variational
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-! The actual orthogonal projector onto the image of a bounded-below map. -/

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The Gram operator on the domain of the map. -/
def gramOperator (U : E →L[ℝ] F) : E →L[ℝ] E := U.adjoint.comp U

theorem gramOperator_inner (U : E →L[ℝ] F) (p q : E) :
    ⟪gramOperator U p, q⟫ = ⟪U p, U q⟫ := by
  exact adjoint_inner_left U _ _

/-- Coercivity of the Gram operator gives an actual bounded inverse. -/
theorem gramOperator_isUnit (U : E →L[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hU : ∀ p : E, c * ‖p‖ ≤ ‖U p‖) : IsUnit (gramOperator U) := by
  let G := gramOperator U
  let B := (innerSL ℝ (E := E)).comp G
  have hB (p q : E) : B p q = ⟪U p, U q⟫ := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, gramOperator_inner]
  have hCo : IsCoercive B := ⟨c ^ 2, by positivity, fun p => calc
    _ = (c * ‖p‖) ^ 2 := by ring
    _ ≤ ‖U p‖ ^ 2 := (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).mpr (hU p)
    _ = B p p := by rw [hB, real_inner_self_eq_norm_sq]⟩
  let e := hCo.continuousLinearEquivOfBilin
  have he : e.toContinuousLinearMap = G := by
    ext p : 1
    apply ext_inner_right ℝ
    intro q
    calc
      _ = B p q := hCo.continuousLinearEquivOfBilin_apply p q
      _ = _ := innerSL_apply_apply (𝕜 := ℝ) (G p) q
  refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, ?_, ?_⟩, he⟩
  · exact ContinuousLinearMap.ext fun p => e.apply_symm_apply p
  · exact ContinuousLinearMap.ext fun p => e.symm_apply_apply p

/-- Orthogonal projection expressed by the Gram inverse. -/
def gramProjection (U : E →L[ℝ] F) : F →L[ℝ] F :=
  U.comp ((Ring.inverse (gramOperator U)).comp U.adjoint)

theorem gramProjection_apply (U : E →L[ℝ] F) (f : F) :
    gramProjection U f = U (Ring.inverse (gramOperator U) (U.adjoint f)) := rfl

/-- The remainder is orthogonal to the full actual image of the map. -/
theorem sub_gramProjection_inner_range_eq_zero (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U))
    (f : F) (p : E) : ⟪f - gramProjection U f, U p⟫ = 0 := by
  let q := Ring.inverse (gramOperator U) (U.adjoint f)
  have hQ : gramOperator U q = U.adjoint f := by
    change (gramOperator U * Ring.inverse (gramOperator U)) (U.adjoint f) = _
    rw [Ring.mul_inverse_cancel _ hU, one_apply_eq_self]
  rw [gramProjection_apply, inner_sub_left, ← adjoint_inner_left, ← gramOperator_inner, hQ, sub_self]

/-- A vector in the image is fixed by the Gram projection. -/
theorem gramProjection_eq_self_of_range (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U))
    (p : E) : gramProjection U (U p) = U p := by
  rw [gramProjection_apply]
  have h : Ring.inverse (gramOperator U) (U.adjoint (U p)) = p := by
    change (Ring.inverse (gramOperator U) * gramOperator U) p = p
    rw [Ring.inverse_mul_cancel _ hU, one_apply_eq_self]
  rw [h]

/-- The exact reflection bound used in the velocity trace estimate. -/
theorem gramProjection_reflection_norm (U : E →L[ℝ] F) (hU : IsUnit (gramOperator U)) (f : F) :
    ‖f - (2 : ℝ) • gramProjection U f‖ = ‖f‖ := by
  let g := gramProjection U f
  have hg : g = U (Ring.inverse (gramOperator U) (U.adjoint f)) := gramProjection_apply U f
  have h : ⟪f - g, g⟫ = 0 := by
    nth_rw 2 [hg]
    exact sub_gramProjection_inner_range_eq_zero U hU f _
  have hInner : ⟪f, g⟫ = ‖g‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h
    exact h
  change ‖f - (2 : ℝ) • g‖ = ‖f‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    real_inner_smul_right, hInner]
  ring

end ChaplyginBlowup.Variational
