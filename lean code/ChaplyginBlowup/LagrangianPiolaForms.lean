import ChaplyginBlowup.AcousticWeightedForces
import Mathlib.Tactic.FieldSimp

/-! Pointwise identities for the principal and first-order coefficients after the Piola transformation of the Jacobi equation with two sources. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- The matrix `Fᵀ F / w` in the Piola kinetic form. -/
def piolaKinetic (w : ℝ) (F : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  w⁻¹ • (F.adjoint * F)

/-- The transpose of the Piola coefficient `Fᵀ (Ω + b I) F / w`. -/
def piolaVelocityCoefficient (w : ℝ) (F A : Space →L[ℝ] Space) (b : ℝ) :
    Space →L[ℝ] Space :=
  w⁻¹ • (F.adjoint * (A - A.adjoint + b • 1) * F).adjoint

theorem piolaKinetic_quadratic (w : ℝ) (F : Space →L[ℝ] Space) (p : Space) :
    ⟪piolaKinetic w F p, p⟫ = w⁻¹ * ‖F p‖ ^ 2 := by
  simp only [piolaKinetic, smul_apply, real_inner_smul_left, mul_apply_eq_comp,
    adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- The pointwise kinetic part of eq:unified-two-Piola-coefficients.
Here `p = η_t`, `q = θ` and `r = θ_t`. -/
theorem piolaKinetic_velocity_identity {w : ℝ} (hw : w ≠ 0)
    (F A : Space →L[ℝ] Space) (b : ℝ) (p q r : Space) :
    let u := w⁻¹ • F p
    let χ := w⁻¹ • F q
    let transportWithResidual := w⁻¹ • F r + A χ
    w * (⟪u, transportWithResidual⟫ - ⟪(A - b • 1) u, χ⟫) =
      ⟪piolaKinetic w F p, r⟫ + ⟪piolaVelocityCoefficient w F A b p, q⟫ := by
  dsimp only [piolaKinetic, piolaVelocityCoefficient]
  simp only [smul_apply, add_apply, sub_apply, mul_apply_eq_comp, one_apply_eq_self,
    map_smul, real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_sub_right,
    inner_sub_left, adjoint_inner_left, adjoint_inner_right]
  field_simp
  ring

/-- The two source terms in eq:round7-Piola-two-sources after the weighted
adjoint has been applied. The test velocity here is `(D + γ) χ`. -/
theorem piolaTwoSource_pairing {w : ℝ} (hw : w ≠ 0)
    (F A : Space →L[ℝ] Space) (G₀ G₁ q r : Space) :
    let χ := w⁻¹ • F q
    let transportWithResidual := w⁻¹ • F r + A χ
    w * (-⟪G₀, χ⟫ + ⟪G₁, transportWithResidual⟫) =
      ⟪F.adjoint (A.adjoint G₁ - G₀), q⟫ + ⟪F.adjoint G₁, r⟫ := by
  dsimp only
  simp only [map_smul, real_inner_smul_right, inner_add_right, inner_sub_left, adjoint_inner_left]
  field_simp
  ring

end ChaplyginBlowup.Acoustic
