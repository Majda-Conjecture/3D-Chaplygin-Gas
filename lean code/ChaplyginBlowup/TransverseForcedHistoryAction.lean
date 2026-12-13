import ChaplyginBlowup.TransverseForcedHistoryProjection

/-! The quadratic form of the transverse projected equation is the
original displacement action after the zero-boundary integration by parts. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 5000000 in
theorem transverseHistoryOperator_quadratic_eq_action {T : ℝ} (hT : 0 < T)
    (U U₁ : TimeL2 T E →L[ℝ] TimeL2 T F)
    (H : TimeL2 T F →L[ℝ] TimeL2 T F) (y : TimeL2 T E) :
    let z := timeForwardIntegral hT.le y
    let x := U z
    let d := U y+U₁ z
    let G := U.adjoint.comp U
    let J := U.adjoint.comp U₁-U₁.adjoint.comp U
    ⟪d,U₁ z⟫+⟪x,U₁ y-H x⟫ = 0 →
    ⟪transverseHistoryOperator hT.le G J y,y⟫ = ‖d‖^2-⟪H x,x⟫ := by
  intro z x d G J hParts
  have he : ⟪transverseHistoryOperator hT.le G J y,y⟫ =
      ⟪U y,U y⟫+⟪U y,U₁ z⟫-⟪U₁ y,x⟫ := by
    simp only [transverseHistoryOperator,G,J,sub_apply,comp_apply,inner_sub_left,
      ← timeForwardIntegral_adjoint hT,adjoint_inner_left,z,x]
    ring
  have hSym₀ : ⟪U₁ z,U y⟫ = ⟪U y,U₁ z⟫ := real_inner_comm _ _
  have hSym₁ : ⟪x,U₁ y⟫ = ⟪U₁ y,x⟫ := real_inner_comm _ _
  have hSym₂ : ⟪x,H x⟫ = ⟪H x,x⟫ := real_inner_comm _ _
  rw [he,← real_inner_self_eq_norm_sq d]
  dsimp only [d] at hParts ⊢
  simp only [inner_add_left,inner_add_right,inner_sub_right,hSym₀,hSym₁,hSym₂] at hParts ⊢
  linarith only [hParts]

end ChaplyginBlowup.Ray
