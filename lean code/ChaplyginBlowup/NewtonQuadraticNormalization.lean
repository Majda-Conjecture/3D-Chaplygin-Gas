import ChaplyginBlowup.NewtonTranslatedQuadraticResidual

/-! Put the Fourier normalization on the linear and bilinear maps,
preserving the actual equation and the actual residual of each step. -/

noncomputable section

namespace ChaplyginBlowup.Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem scaledQuadraticResidual_eq (k : ℝ) (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (u : E) :
    (k • A) u+(k • B) u u = k • (A u+B u u) :=
  (smul_add k (A u) (B u u)).symm

theorem scaledQuadraticDerivative_eq (k : ℝ) (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (u w : E) :
    (k • A) w+(k • B) u w+(k • B) w u = k • (A w+B u w+B w u) := by
  change (k • A w)+(k • B u w)+(k • B w u) = k • (A w+B u w+B w u)
  rw [smul_add k (A w+B u w) (B w u),smul_add k (A w) (B u w)]

theorem scaledQuadraticNewtonEquation_of_physical (k : ℝ)
    (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (u w : E)
    (hEq : k • (A w+B u w+B w u) = -(k • (A u+B u u))) :
    (k • A) w+(k • B) u w+(k • B) w u = -((k • A) u+(k • B) u u) :=
  (scaledQuadraticDerivative_eq k A B u w).trans
    (hEq.trans (congrArg Neg.neg (scaledQuadraticResidual_eq k A B u)).symm)

end ChaplyginBlowup.Newton
