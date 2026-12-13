import ChaplyginBlowup.LagrangianVelocityCoefficient
import ChaplyginBlowup.LagrangianPiolaForms

/-! The actual Gram coefficient and the transposed Piola drift in section 3.8. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem inverseSqrt_square {w : ℝ} (hw : 0 ≤ w) : (Real.sqrt w)⁻¹ ^ 2 = w⁻¹ := by
  rw [inv_pow,Real.sq_sqrt hw]

theorem piolaKinetic_eq_scaledGram {w : ℝ} (hw : 0 ≤ w) (F : Space →L[ℝ] Space) :
    let U := (Real.sqrt w)⁻¹ • F
    U.adjoint * U = piolaKinetic w F := by
  intro U
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_right ℝ
  intro q
  change ⟪U.adjoint (U p),q⟫ = ⟪(w⁻¹ • (F.adjoint * F)) p,q⟫
  simp only [adjoint_inner_left,U,smul_apply,real_inner_smul_left,real_inner_smul_right,mul_apply_eq_comp]
  rw [← mul_assoc, ← sq, inverseSqrt_square hw]

theorem piolaVelocityCoefficient_eq_scaledGram {w : ℝ} (hw : 0 ≤ w)
    (F A : Space →L[ℝ] Space) (b : ℝ) :
    let U := (Real.sqrt w)⁻¹ • F
    U.adjoint * (A.adjoint - A + b • 1) * U = piolaVelocityCoefficient w F A b := by
  intro U
  have hAdj : (A - A.adjoint + b • (1 : Space →L[ℝ] Space)).adjoint =
      A.adjoint - A + b • 1 := by
    rw [map_add,map_sub,adjoint_adjoint,map_smulₛₗ,adjoint_one]
    simp
  have hEq : (F.adjoint * (A - A.adjoint + b • 1) * F).adjoint =
      F.adjoint * (A.adjoint - A + b • 1) * F := by
    change (((F.adjoint.comp (A - A.adjoint + b • 1)).comp F).adjoint) = _
    rw [adjoint_comp,adjoint_comp,adjoint_adjoint,hAdj]
    exact (comp_assoc _ _ _)
  rw [piolaVelocityCoefficient,hEq]
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_right ℝ
  intro q
  let C := A.adjoint - A + b • (1 : Space →L[ℝ] Space)
  change ⟪U.adjoint (C (U p)),q⟫ = ⟪(w⁻¹ • (F.adjoint * C * F)) p,q⟫
  simp only [adjoint_inner_left,U,smul_apply,real_inner_smul_left,real_inner_smul_right,mul_apply_eq_comp,map_smul]
  rw [← mul_assoc, ← sq, inverseSqrt_square hw]

end ChaplyginBlowup.Acoustic
