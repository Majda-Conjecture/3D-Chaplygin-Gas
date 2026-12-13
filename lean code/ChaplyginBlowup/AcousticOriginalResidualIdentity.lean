import ChaplyginBlowup.AcousticSkewCoefficientPath

/-! The two residual conventions on the actual original sound speed. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- The two residual expressions agree at every nonzero sound value.
The identity also holds for Lean's total derivatives at endpoints of a
closed slab, where an ambient differentiability hypothesis is unnecessary. -/
theorem relativeMassResidual_inv_sound_of_ne_zero
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime} (hz : c z ≠ 0) :
    relativeMassResidual (fun y => (c y)⁻¹) v z =
      spatialDivergence v z-materialDerivative v c z/c z := by
  by_cases hc : DifferentiableAt ℝ c z
  · exact relativeMassResidual_inv_sound hc hz
  · have hρ : ¬DifferentiableAt ℝ (fun y => (c y)⁻¹) z := by
      intro hr
      have hi : DifferentiableAt ℝ (fun y => ((c y)⁻¹)⁻¹) z := hr.inv (inv_ne_zero hz)
      rw [show (fun y => ((c y)⁻¹)⁻¹) = c from funext fun y => inv_inv (c y)] at hi
      exact hc hi
    rw [relativeMassResidual,materialDerivative,materialDerivative,
      fderiv_zero_of_not_differentiableAt hρ,fderiv_zero_of_not_differentiableAt hc]
    simp
    field_simp [hz]

end ChaplyginBlowup.Acoustic
