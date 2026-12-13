import ChaplyginBlowup.GramProjection

/-! The lower bound on the actual frame gives the squared bound on its
Gram inverse, uniformly at each physical label and time. -/

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 6300000 in
theorem gramOperator_isUnit_and_inverse_norm_le_of_frameBound
    (Q : E →L[ℝ] F) {Kf : ℝ} (hKf : 0 < Kf)
    (hFrame : ∀ z, ‖z‖ ≤ Kf*‖Q z‖) :
    IsUnit (gramOperator Q) ∧ ‖Ring.inverse (gramOperator Q)‖ ≤ Kf^2 := by
  let G := gramOperator Q
  let N := Ring.inverse G
  have hUnit : IsUnit G := by
    apply gramOperator_isUnit Q (inv_pos.mpr hKf)
    intro z
    rw [inv_mul_le_iff₀ hKf]
    exact hFrame z
  refine ⟨hUnit,N.opNorm_le_bound (sq_nonneg Kf) ?_⟩
  intro y
  let z := N y
  have hGz : G z = y :=
    congrArg (fun L : E →L[ℝ] E => L y) (Ring.mul_inverse_cancel G hUnit)
  have hInner : ‖Q z‖^2 = ⟪y,z⟫ := by
    rw [← real_inner_self_eq_norm_sq,← gramOperator_inner Q z z,hGz]
  have hSquare : ‖z‖*‖z‖ ≤ (Kf^2*‖y‖)*‖z‖ := by
    calc
      _ = ‖z‖^2 := (pow_two _).symm
      _ ≤ (Kf*‖Q z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hFrame z) _
      _ = Kf^2*⟪y,z⟫ := by rw [mul_pow,hInner]
      _ ≤ Kf^2*(‖y‖*‖z‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm y z) (sq_nonneg Kf)
      _ = _ := (mul_assoc _ _ _).symm
  change ‖z‖ ≤ Kf^2*‖y‖
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (sq_nonneg Kf) (norm_nonneg y)
  · exact le_of_mul_le_mul_right hSquare hz

end ChaplyginBlowup.Variational
