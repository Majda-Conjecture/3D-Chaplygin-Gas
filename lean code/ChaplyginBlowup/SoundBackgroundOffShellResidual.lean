import ChaplyginBlowup.AcousticOriginalResidualIdentity
import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.SoundEnthalpyCalculus
import ChaplyginBlowup.JacobiPhysicalCoefficients

/-! The background coefficients in the linear estimate are the original
off-shell sound residual and its spatial derivative. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem relativeMassResidual_inv_sound_eq_neg_soundResidual_div
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime} (hc : c z ≠ 0) :
    relativeMassResidual (fun y => (c y)⁻¹) v z = -(soundResidual v c z).2/c z := by
  rw [relativeMassResidual_inv_sound_of_ne_zero hc,soundResidual]
  field_simp
  ring

set_option maxHeartbeats 5000000 in
theorem momentumResidual_inv_sound_eq_soundResidual_fst
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) :
    momentumResidual (fun y => (c y)⁻¹) v z = (soundResidual v c z).1 := by
  have hH : chaplyginEnthalpy (fun y => (c y)⁻¹) = fun y => (1-c y^2)/2 := by
    funext y
    simp only [chaplyginEnthalpy,inv_inv]
  have hNumerator : DifferentiableAt ℝ (fun y => 1-c y^2) z := (hc.pow 2).const_sub 1
  have hD : DifferentiableAt ℝ (fun y => (1-c y^2)/2) z := by
    simpa only [div_eq_mul_inv] using hNumerator.mul_const (2:ℝ)⁻¹
  have hSlice : DifferentiableAt ℝ (fun x : Space => c (z.1,x)) z.2 :=
    hc.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  rw [momentumResidual,hH,spatialGradient_slice hD,soundResidual,spatialGradient_slice hc,
    enthalpy_gradient_of_soundSpeed hSlice]
  simp only [neg_smul,sub_eq_add_neg]

theorem velocityJacobian_momentumResidual_inv_sound_eq_soundResidual
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} (t : ℝ)
    (hc : ∀ x, DifferentiableAt ℝ c (t,x)) (x : Space) :
    velocityJacobian (momentumResidual (fun y => (c y)⁻¹) v) (t,x) =
      fderiv ℝ (fun y => (soundResidual v c (t,y)).1) x := by
  unfold velocityJacobian
  exact congrArg (fun f : Space → Space => fderiv ℝ f x)
    (funext fun y => momentumResidual_inv_sound_eq_soundResidual_fst (hc y))

end ChaplyginBlowup.Acoustic
