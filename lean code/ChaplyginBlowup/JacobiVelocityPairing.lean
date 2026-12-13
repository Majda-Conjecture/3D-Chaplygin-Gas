import ChaplyginBlowup.TimeJacobiVariational
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The curvature and time integration by parts give the velocity test form. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With the true curvature identity and the product rule pairing, the
Jacobi form equals the velocity pairing against the same test. -/
theorem jacobi_pairing_to_velocity (A A' K Γ B : E →L[ℝ] E)
    (hK : ∀ x, K x = Γ (A x) + Γ (A x) - (A' x + A (A x)))
    (hComm : ∀ x, A (Γ x) = Γ (A x))
    (hSym : ∀ x y, ⟪x, Γ y⟫ = ⟪Γ x, y⟫) (x d y c : E)
    (hParts : ⟪A' x + A (d - Γ x), y⟫ + ⟪A x, c - Γ y⟫ = 0) :
    let u := d - A x
    ⟪d,c⟫ - ⟪K x,y⟫ + ⟪B d,y⟫ - ⟪B (A x),y⟫ =
      ⟪u,c⟫ - ⟪(A - B) u,y⟫ := by
  intro u
  simp only [map_sub, hComm, inner_add_left, inner_sub_left, inner_sub_right, hSym] at hParts
  dsimp only [u]
  simp only [hK x, sub_apply, map_sub, inner_add_left, inner_sub_left]
  linarith only [hParts]

/-- Removing the differentiated source gives the actual projected-momentum
test, including the velocity-gradient transpose in the ordinary source. -/
theorem velocity_piola_weak_test [CompleteSpace E] (A B : E →L[ℝ] E)
    (u χ p G₀ G₁ : E)
    (h : ⟪u,p + A χ⟫ - ⟪(A - B) u,χ⟫ = -⟪G₀,χ⟫ + ⟪G₁,p + A χ⟫) :
    ⟪u - G₁,p⟫ + ⟪G₀ - A.adjoint G₁ - (A - A.adjoint - B) u,χ⟫ = 0 := by
  simp only [inner_add_right, inner_sub_left, sub_apply, adjoint_inner_left] at h ⊢
  linarith only [h]

end ChaplyginBlowup.TimeSobolev
