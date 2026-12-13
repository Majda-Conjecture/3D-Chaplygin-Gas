import ChaplyginBlowup.TimeBackwardIntegral

/-! The original fixed-projection equation acting on the Piola time derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {T : ℝ}

/-- The time integral of the lower-order term gives the actual fixed
operator on the Piola derivative, in addition to the Gram term. -/
def piolaJacobiOperator (hT : 0 ≤ T)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A B : TimeL2 T F →L[ℝ] TimeL2 T F) :
    TimeL2 T E →L[ℝ] TimeL2 T E :=
  U.adjoint.comp U + (timeBackwardIntegral hT).comp (U.adjoint.comp ((A.adjoint - A + B).comp U))

def piolaJacobiSource (hT : 0 ≤ T)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A : TimeL2 T F →L[ℝ] TimeL2 T F)
    (G₀ G₁ : TimeL2 T F) : TimeL2 T E :=
  U.adjoint G₁ + timeBackwardIntegral hT (U.adjoint (A.adjoint G₁ - G₀))

set_option maxHeartbeats 2600000 in
/-- The projected weak momentum tests give the constrained equation on the
mean-zero derivative space and exactly the original two source terms. -/
theorem piolaJacobiOperator_eq_fixedProjection (hT : 0 < T)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (G₀ G₁ : TimeL2 T F) (η : H10 (E := E) T)
    (hWeak : let u := U (η : Graph T E).snd
      let f := G₀ - A.adjoint G₁ - (A - A.adjoint - B) u
      ∀ θ : Graph T E, θ ∈ H10 (E := E) T →
        ⟪u - G₁,U θ.snd⟫ + ⟪f,U θ.fst⟫ = 0) :
    let W := (totalTimeIntegral (E := E) hT.le).ker
    let q := (η : Graph T E).snd
    q ∈ W ∧ W.starProjection (piolaJacobiOperator hT.le U A B q) =
      W.starProjection (piolaJacobiSource hT.le U A G₀ G₁) := by
  intro W q
  have hZero := (H10_eq_forwardIntegralGraph hT η).1
  refine ⟨hZero,?_⟩
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (W.starProjection_apply_mem _)
  intro d hd
  have hInner := W.starProjection_inner_eq_zero (piolaJacobiOperator hT.le U A B q) d hd
  rw [inner_sub_left,sub_eq_zero] at hInner
  rw [inner_sub_left, ← hInner]
  have hθ := timeForwardIntegral_mem_H10 hT d (show totalTimeIntegral hT.le d = 0 from hd)
  have he := hWeak (WithLp.toLp 2 (timeForwardIntegral hT.le d,d)) hθ
  change ⟪U q - G₁,U d⟫ + ⟪G₀ - A.adjoint G₁ - (A - A.adjoint - B) (U q),
    U (timeForwardIntegral hT.le d)⟫ = 0 at he
  simp only [piolaJacobiOperator,piolaJacobiSource,← timeForwardIntegral_adjoint hT,
    add_apply,comp_apply,adjoint_inner_left,sub_apply,inner_add_left,inner_sub_left]
  simp only [inner_sub_left,sub_apply,adjoint_inner_left] at he
  linarith only [he]

end ChaplyginBlowup.Variational
