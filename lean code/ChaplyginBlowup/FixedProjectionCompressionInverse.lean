import ChaplyginBlowup.FixedProjectionVariational
import Mathlib.Analysis.Normed.Operator.Banach

/-! Realize the coercive projected equation as an invertible bounded
operator on its original fixed closed subspace. -/

noncomputable section

open Function ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compress an ambient operator by the given inclusion and projection. -/
def fixedProjectionCompression (W : Submodule ℝ H) [CompleteSpace W] :
    (H →L[ℝ] H) →L[ℝ] (W →L[ℝ] W) :=
  ((compL ℝ W H W) W.orthogonalProjectionOnto).comp ((compL ℝ W H H).flip W.subtypeL)

theorem fixedProjectionCompression_apply (W : Submodule ℝ H) [CompleteSpace W]
    (A : H →L[ℝ] H) (w : W) :
    (fixedProjectionCompression W A w : H) = W.starProjection (A (w : H)) := rfl

set_option maxHeartbeats 6500000 in
theorem fixedProjectionCompression_isUnit_and_inverse_bound
    (W : Submodule ℝ H) [CompleteSpace W] (A : H →L[ℝ] H) {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ W, κ*‖y‖^2 ≤ ⟪A y,y⟫) :
    let B := fixedProjectionCompression W A
    IsUnit B ∧ ‖Ring.inverse B‖ ≤ κ⁻¹ := by
  intro B
  have hB (w : W) : (B w : H) = W.starProjection (A (w : H)) :=
    fixedProjectionCompression_apply W A w
  have hInj : Injective B := by
    intro u v huv
    obtain ⟨y,_,_,hUnique⟩ := exists_fixedProjection_solution W A hκ hCo (A (u:H))
    have hv : W.starProjection (A v) = W.starProjection (A u) := by
      rw [← hB v,← hB u,huv]
    exact (hUnique u rfl).trans (hUnique v hv).symm
  have hSurj : Surjective B := by
    intro v
    obtain ⟨u,hu,_,_⟩ := exists_fixedProjection_solution W A hκ hCo (v:H)
    refine ⟨u,Subtype.ext ?_⟩
    rw [hB u,hu,W.starProjection_eq_self_iff.mpr v.property]
  have hUnit : IsUnit B := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hInj,hSurj⟩
  refine ⟨hUnit,(Ring.inverse B).opNorm_le_bound (inv_nonneg.mpr hκ.le) ?_⟩
  intro v
  let w := Ring.inverse B v
  have hEq₀ : B w = v := by
    exact congrArg (fun L : W →L[ℝ] W => L v) (Ring.mul_inverse_cancel B hUnit)
  have hEq : W.starProjection (A w) = W.starProjection (v : H) := by
    rw [← hB w,hEq₀,W.starProjection_eq_self_iff.mpr v.property]
  have hBound := fixedProjection_solution_bound W A hCo w.property hEq
  rw [W.starProjection_eq_self_iff.mpr v.property] at hBound
  change κ*‖w‖ ≤ ‖v‖ at hBound
  change ‖w‖ ≤ κ⁻¹*‖v‖
  rw [← div_eq_inv_mul,le_div_iff₀ hκ,mul_comm]
  exact hBound

end ChaplyginBlowup.Variational
