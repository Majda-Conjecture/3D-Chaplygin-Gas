import ChaplyginBlowup.SoundProfileHessian

/-! Outside the oscillatory support the enthalpy perturbation preserves
the weighted quadratic-frequency decay of the actual mean sound field. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13500000 in
theorem meanSoundEnthalpyHessian_le_of_weighted_jets {c d : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (x : Space) (hcx : c x ≠ 0)
    {δ Cc Gc Hc M₀ M₁ M₂ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    let H (f : Space → ℝ) := fderiv ℝ (gradient f) x
    let ent (f : Space → ℝ) (y : Space) := (1-f y^2)/2
    |c x| ≤ Cc → ‖gradient c x‖ ≤ Gc → ‖H c‖ ≤ Hc →
    |d x| ≤ M₀*δ → ‖gradient d x‖ ≤ M₁*δ → ‖H d‖ ≤ M₂*δ →
    ‖H (ent (c+d))-H (ent c)‖ ≤ (Cc*M₂+M₀*(Hc+M₂)+M₁*Gc+(Gc+M₁)*M₁)*δ := by
  intro H ent hC hG hH hVal hGrad hHess
  obtain ⟨E,hE,hErr⟩ := exists_enthalpyHessian_split_of_packet hc hd hcx 0 0 0
  have hLead : leadingPacketEnthalpyHessian (0:Space) 0 0 = 0 := by simp [leadingPacketEnthalpyHessian]
  rw [hLead,zero_add] at hE
  change H (ent (c+d))-H (ent c) = E at hE
  have hR : ‖E‖ ≤ |c x| * ‖H d‖+|d x| * ‖H (c+d)‖+
      ‖gradient d x‖*‖gradient c x‖+‖gradient c x+gradient d x‖*‖gradient d x‖ := by
    simpa only [mul_zero,zero_div,zero_smul,sub_zero] using hErr
  have hGradEq : gradient (c+d) = gradient c+gradient d :=
    gradient_add_of_differentiable (hc.differentiable (by simp)) (hd.differentiable (by simp))
  have hHEq : H (c+d) = H c+H d := by
    dsimp only [H]
    rw [hGradEq]
    exact fderiv_add ((smooth_gradient hc).differentiable (by simp) x)
      ((smooth_gradient hd).differentiable (by simp) x)
  have hHc' : ‖H (c+d)‖ ≤ Hc+M₂ := by
    rw [hHEq]
    exact (norm_add_le _ _).trans (add_le_add hH (hHess.trans (mul_le_of_le_one_right hM₂ hδ₁)))
  have hG' : ‖gradient c x+gradient d x‖ ≤ Gc+M₁ :=
    (norm_add_le _ _).trans (add_le_add hG (hGrad.trans (mul_le_of_le_one_right hM₁ hδ₁)))
  have hR₁ := mul_le_mul hC hHess (norm_nonneg _) ((abs_nonneg _).trans hC)
  have hR₂ := mul_le_mul hVal hHc' (norm_nonneg _) (mul_nonneg hM₀ hδ)
  have hR₃ := mul_le_mul hGrad hG (norm_nonneg _) (mul_nonneg hM₁ hδ)
  have hR₄ := mul_le_mul hG' hGrad (norm_nonneg _) ((norm_nonneg _).trans hG')
  rw [hE]
  exact (hR.trans (add_le_add (add_le_add (add_le_add hR₁ hR₂) hR₃) hR₄)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
