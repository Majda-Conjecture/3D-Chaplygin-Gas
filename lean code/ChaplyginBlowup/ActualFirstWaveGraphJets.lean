import ChaplyginBlowup.SoundProfileExpansion

/-! The actual leading velocity on the phase graph. Its fast first
derivative uses the amplitude at the same point, while derivatives of
the amplitude still carry an inverse frequency. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 3000000 in
theorem firstWaveGraph_value_and_derivative {freq A Dₐ Dφ F F₁ : ℝ} (hfq : 0 < freq)
    {a : SpaceTime → Space} {φ : SpaceTime → ℝ} {f : ℝ → ℝ} (z : SpaceTime)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f (freq*φ z))
    (hA : ‖a z‖ ≤ A) (hDₐ : ‖fderiv ℝ a z‖ ≤ Dₐ) (hDφ : ‖fderiv ℝ φ z‖ ≤ Dφ)
    (hF : |f (freq*φ z)| ≤ F) (hF₁ : |deriv f (freq*φ z)| ≤ F₁) :
    let U (w : SpaceTime) := freq⁻¹ • (f (freq*φ w) • a w)
    ‖U z‖ ≤ (F*A)*freq⁻¹ ∧ ‖fderiv ℝ U z‖ ≤ (F*Dₐ)*freq⁻¹+F₁*A*Dφ := by
  intro U
  let P (w : SpaceTime) := freq*φ w
  let J := (fderiv ℝ f (P z)).comp (freq • fderiv ℝ φ z)
  have hP : HasFDerivAt P (freq • fderiv ℝ φ z) z := hφ.hasFDerivAt.const_smul freq
  have hJ : HasFDerivAt (f ∘ P) J z := hf.hasFDerivAt.comp z hP
  have hU : HasFDerivAt U (freq⁻¹ • (f (P z) • fderiv ℝ a z+J.smulRight (a z))) z :=
    (hJ.smul ha.hasFDerivAt).const_smul freq⁻¹
  have hν := inv_nonneg.mpr hfq.le
  have hF₀ := (abs_nonneg _).trans hF
  have hA₀ := (norm_nonneg _).trans hA
  have hDφ₀ := (norm_nonneg _).trans hDφ
  have hF₁₀ := (abs_nonneg _).trans hF₁
  have hJ' : ‖J‖ ≤ F₁*(freq*Dφ) := by
    apply (opNorm_comp_le _ _).trans
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg hfq.le]
    exact mul_le_mul hF₁ (mul_le_mul_of_nonneg_left hDφ hfq.le) (mul_nonneg hfq.le (norm_nonneg _)) hF₁₀
  constructor
  · dsimp only [U]
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hν,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hF hA (norm_nonneg _) hF₀) hν).trans_eq (by ring)
  · rw [hU.fderiv,norm_smul,Real.norm_of_nonneg hν]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hν).trans
    rw [norm_smul,Real.norm_eq_abs,norm_smulRight_apply]
    calc
      _ ≤ freq⁻¹*(F*Dₐ+(F₁*(freq*Dφ))*A) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hF hDₐ (norm_nonneg _) hF₀) (mul_le_mul hJ' hA (norm_nonneg _)
          (mul_nonneg hF₁₀ (mul_nonneg hfq.le hDφ₀)))) hν
      _ = _ := by field_simp [hfq.ne'] <;> ring

end ChaplyginBlowup.Acoustic
