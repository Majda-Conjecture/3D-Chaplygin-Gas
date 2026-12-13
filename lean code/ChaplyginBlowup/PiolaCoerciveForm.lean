import ChaplyginBlowup.JacobiFixedProjection
import ChaplyginBlowup.JacobiVelocityPairing
import ChaplyginBlowup.SlabCoefficientBounds

/-! Transfer the original displacement coercivity to the actual Piola derivative. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

set_option maxHeartbeats 2800000 in
/-- On the same displacement graph, the two quadratic forms agree exactly. -/
theorem piolaJacobiOperator_quadratic_eq_displacementForm (hT : 0 < T)
    (U A A' K Γ B : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hK : ∀ x, K x = Γ (A x) + Γ (A x) - (A' x + A (A x)))
    (hComm : ∀ x, A (Γ x) = Γ (A x))
    (hSym : ∀ x y, ⟪x, Γ y⟫ = ⟪Γ x, y⟫)
    (p x d : TimeL2 T E) (hValue : U (timeForwardIntegral hT.le p) = x)
    (hVelocity : U p = d - A x)
    (hParts : ⟪A' x + A (d - Γ x), x⟫ + ⟪A x, d - Γ x⟫ = 0) :
    ⟪piolaJacobiOperator hT.le U A B p,p⟫ =
      ⟪d,d⟫ - ⟪K x,x⟫ + ⟪B d,x⟫ - ⟪B (A x),x⟫ := by
  have hv := jacobi_pairing_to_velocity A A' K Γ B hK hComm hSym x d x d hParts
  change ⟪d,d⟫ - ⟪K x,x⟫ + ⟪B d,x⟫ - ⟪B (A x),x⟫ =
    ⟪d - A x,d⟫ - ⟪(A - B) (d - A x),x⟫ at hv
  rw [← hVelocity] at hv
  rw [hv]
  simp only [piolaJacobiOperator,← timeForwardIntegral_adjoint hT,add_apply,comp_apply,
    inner_add_left,adjoint_inner_left,hValue]
  have hd : d = U p + A x := (eq_add_of_sub_eq hVelocity.symm)
  rw [hd]
  simp only [add_apply,sub_apply,inner_add_left,inner_sub_left,inner_add_right,adjoint_inner_left]
  ring

/-- The original displacement margin gives the stated Piola coercivity constant. -/
theorem piolaJacobiOperator_coercive_of_displacement {a N C κ : ℝ}
    (ha : 0 ≤ a) (hN : 0 ≤ N) (hC : 0 < C) (hκ : 0 < κ)
    (hT : 0 < T) (U A B : TimeL2 T E →L[ℝ] TimeL2 T E) (hA : ‖A‖ ≤ N)
    (p x d : TimeL2 T E) (hValue : ‖x‖ ≤ a * ‖d‖) (hVelocity : U p = d - A x)
    (hInv : ‖p‖ ≤ C * ‖U p‖)
    (hF : κ * ‖d‖ ^ 2 ≤ ⟪piolaJacobiOperator hT.le U A B p,p⟫) :
    (κ / (C ^ 2 * (1 + a * N) ^ 2)) * ‖p‖ ^ 2 ≤ ⟪piolaJacobiOperator hT.le U A B p,p⟫ := by
  have hVel : ‖U p‖ ≤ ‖d‖ + N * ‖x‖ := by
    rw [hVelocity]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (A.le_of_opNorm_le hA x))
  exact jacobiPiola_coercivity_bound ha hN hκ hC (norm_nonneg d) hValue hVel hInv (norm_nonneg p) hF

end ChaplyginBlowup.Variational
