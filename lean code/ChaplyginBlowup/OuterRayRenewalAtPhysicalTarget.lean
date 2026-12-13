import ChaplyginBlowup.RayPhysicalNextFrame
import ChaplyginBlowup.RayRenewalBounds
import ChaplyginBlowup.OuterFrameCouplingSeries

/-! The stronger stage budget at order sixty gives the summable coupling
and the normalized tilt of the actual central ray at the target. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

theorem PhysicalGeometryData.frame_error_le_inv_pow_ten
    {Label : Type*} (D : PhysicalGeometryData Label) {x : ℝ}
    (hx : 12000 ≤ x) (hxy : x ≤ D.y⁻¹)
    (budget : 1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1) :
    30000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ (x^10)⁻¹ := by
  have hx₀ : 0 < x := by linarith only [hx]
  have target : D.y⁻¹ ≤ D.target := by
    apply (le_div_iff₀ D.sigma_pos).mpr
    exact mul_le_of_le_one_right (inv_nonneg.mpr D.y_pos.le) (by linarith only [D.sigma_small])
  have leTheta := hxy.trans (target.trans D.target_le_Theta)
  have thirty : 30 ≤ D.Θ^10 := calc
    (30:ℝ) ≤ x := by linarith only [hx]
    _ ≤ D.Θ := leTheta
    _ = D.Θ^1 := (pow_one _).symm
    _ ≤ D.Θ^10 := pow_le_pow_right₀ D.Theta_lower (by decide)
  have small := mul_le_mul thirty (pow_le_pow_left₀ hx₀.le leTheta 10)
    (pow_nonneg hx₀.le 10) (pow_nonneg D.Theta_pos.le 10)
  have hK : 0 ≤ neighborStabilityConstant :=
    (by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  rw [← one_div]
  apply (le_div_iff₀ (pow_pos hx₀ 10)).mpr
  calc
    _ = (1000000*neighborStabilityConstant*D.error*D.Θ^40)*(30*x^10) := by ring
    _ ≤ (1000000*neighborStabilityConstant*D.error*D.Θ^40)*(D.Θ^10*D.Θ^10) :=
      mul_le_mul_of_nonneg_left small (by positivity [D.error_nonneg,D.Theta_pos])
    _ = 1000000*neighborStabilityConstant*D.error*D.Θ^60 := by ring
    _ ≤ 1 := budget

theorem PhysicalGeometryConclusion.frame_renewal_at_physical_target
    {Label : Type*} {D : PhysicalGeometryData Label} {F F₁ Z Z₁ : ℝ → ℝ}
    (geom : PhysicalGeometryConclusion D F F₁ Z Z₁) {x : ℝ}
    (hx : 12000 ≤ x) (hxy : x ≤ D.y⁻¹) (tilt : D.σ^2*x^2 ≤ 2)
    (budget : 1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1) :
    let p := unit (D.r D.center D.targetTime)
    let q := unit (D.w D.center D.targetTime)
    let M := D.M D.center D.targetTime
    let a := frameMatrix M p q 0 1
    let β := frameMatrix M p q 2 1 / a
    a = D.nextCoupling ∧ β = D.nextTilt ∧
      |a/D.a-1| ≤ 22*(x^4)⁻¹ ∧ β*(D.y⁻¹)^2 ∈ Icc (1/2) 2 := by
  intro p q M a β
  have ha : a = D.nextCoupling := rfl
  have hb : β = D.nextTilt := rfl
  refine ⟨ha,hb,?_⟩
  rw [ha,hb]
  apply frame_renewal_step hx hxy D.sigma_pos.le tilt
    (PhysicalGeometryData.frame_error_le_inv_pow_ten D hx hxy budget)
  · simpa only [← inv_pow,inv_inv] using geom.next_frame.1
  · exact geom.next_frame.2

end ChaplyginBlowup.Ray
