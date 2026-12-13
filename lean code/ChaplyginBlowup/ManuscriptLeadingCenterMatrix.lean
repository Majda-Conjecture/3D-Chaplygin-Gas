import ChaplyginBlowup.ManuscriptAngularProfile
import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame

/-! Normalize the actual fast matrix at the fixed spatial center.
The derivative and amplitude are those of the literal packet. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

/-- At a centered phase, the principal angular derivative is the physical
Mach factor times the normalized shear of the measured covector and amplitude. -/
theorem manuscript_leading_center_matrix
    {ν freq μ α : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1)
    {φ : Space → ℝ} {a : Space → Space} {m u : Space}
    (hOrigin : φ 0 = 0) (hPhase : HasFDerivAt φ (innerSL ℝ m) 0)
    (hAmplitude : a 0 = (μ*α) • u) :
    let height := α*(‖m‖*‖u‖)/ν
    (fderiv ℝ φ 0).smulRight (deriv (ManuscriptPacketAngle.profile ν) (freq*φ 0) • a 0) =
      (μ*height) • (innerSL ℝ (unit m)).smulRight (unit u) := by
  intro height
  rw [hPhase.fderiv,hOrigin,mul_zero,ManuscriptPacketAngle.profile_slope_zero hν hν₁,hAmplitude]
  by_cases hm : m = 0
  · simp [hm,unit]
  by_cases hu : u = 0
  · simp [hu,unit]
  apply ContinuousLinearMap.ext
  intro e
  simp only [height,unit,smulRight_apply,smul_apply,innerSL_apply_apply,real_inner_smul_left,smul_smul]
  congr 1
  field_simp [hν.ne',norm_ne_zero_iff.mpr hm,norm_ne_zero_iff.mpr hu] <;> ring

end ChaplyginBlowup.Seed
