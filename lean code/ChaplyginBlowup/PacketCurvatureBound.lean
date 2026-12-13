import ChaplyginBlowup.JacobiPhysicalCoefficients
import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame

/-! The positive part of the physical enthalpy Hessian only sees the
negative part of the packet slope in its positive orientation window. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open EulerPacketNormalizedPrimary

def leadingPacketEnthalpyHessian (m : Space) (strength slope : ℝ) : Space →L[ℝ] Space :=
  (-2*strength*slope) • rankOne ℝ (unit m) (unit m)

theorem leadingPacketEnthalpyHessian_eq (m : Space) (strength slope : ℝ) :
    leadingPacketEnthalpyHessian m strength slope =
      (-2*strength*slope/‖m‖^2) • rankOne ℝ m m := by
  unfold leadingPacketEnthalpyHessian
  apply ContinuousLinearMap.ext
  intro d
  simp only [unit,smul_apply,rankOne_apply,real_inner_smul_left,smul_smul]
  congr 1
  rw [div_eq_mul_inv,pow_two,mul_inv_rev]
  ring

theorem leadingPacketEnthalpyHessian_quadratic_upper {m : Space} (hm : m ≠ 0)
    {strength slope S F : ℝ} (hstrength : 0 ≤ strength) (hS : strength ≤ S)
    (hF : 0 ≤ F) (hf : -slope ≤ F) (x : Space) :
    ⟪leadingPacketEnthalpyHessian m strength slope x,x⟫_ℝ ≤ (2*S*F)*‖x‖^2 := by
  have hs : -2*strength*slope ≤ 2*S*F := by
    calc
      -2*strength*slope = (2*strength)*(-slope) := by ring
      _ ≤ (2*strength)*F := mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ 2*S*F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) hF
  have hInner : |⟪unit m,x⟫_ℝ| ≤ ‖x‖ := by
    simpa only [unit_norm hm,one_mul] using abs_real_inner_le_norm (unit m) x
  have hSquare : ⟪unit m,x⟫_ℝ^2 ≤ ‖x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hInner 2
  have hSF : 0 ≤ 2*S*F := mul_nonneg (mul_nonneg (by norm_num) (hstrength.trans hS)) hF
  simp only [leadingPacketEnthalpyHessian,smul_apply,rankOne_apply,real_inner_smul_left,← pow_two]
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hSquare hSF)

theorem effectiveJacobiCurvature_upper_of_packet_hessian {ρ : SpaceTime → ℝ} {v : SpaceTime → Space}
    {z : SpaceTime} {m : Space} (hm : m ≠ 0)
    {strength slope S F K ε r : ℝ} (hstrength : 0 ≤ strength) (hS : strength ≤ S)
    (hF : 0 ≤ F) (hf : -slope ≤ F)
    (H E : Space →L[ℝ] Space)
    (hH : ∀ x, ⟪H x,x⟫_ℝ ≤ K*‖x‖^2) (hE : ‖E‖ ≤ ε)
    (hSplit : velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z =
      H+leadingPacketEnthalpyHessian m strength slope+E)
    (hResidual : ‖relativeMassResidual ρ v z • velocityJacobian v z -
      velocityJacobian (momentumResidual ρ v) z‖ ≤ r) (x : Space) :
    ⟪effectiveJacobiCurvature ρ v z x,x⟫_ℝ ≤ (K+2*S*F+ε+r)*‖x‖^2 := by
  let D := relativeMassResidual ρ v z • velocityJacobian v z -
    velocityJacobian (momentumResidual ρ v) z
  have hJac : jacobiCurvature ρ v z = H+leadingPacketEnthalpyHessian m strength slope+E+D := by
    rw [jacobiCurvature,hSplit]
    dsimp only [D]
    abel
  have hQuad (A : Space →L[ℝ] Space) {B : ℝ} (hA : ‖A‖ ≤ B) :
      ⟪A x,x⟫_ℝ ≤ B*‖x‖^2 := by
    calc
      _ ≤ |⟪A x,x⟫_ℝ| := le_abs_self _
      _ ≤ ‖A x‖*‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (B*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hA x) (norm_nonneg _)
      _ = _ := by ring
  rw [← jacobiCurvature_quadratic_eq,hJac]
  simp only [add_apply,inner_add_left]
  have hp := leadingPacketEnthalpyHessian_quadratic_upper hm hstrength hS hF hf x
  nlinarith only [hH x,hp,hQuad E hE,hQuad D hResidual]

end ChaplyginBlowup.Acoustic
