import ChaplyginBlowup.SoundEnthalpyCalculus
import ChaplyginBlowup.MorawetzCurrent

/-! Combine the original second acoustic term and the actual available
slow tail in the spatial jets used for the signed enthalpy estimate. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem soundProfileSoundSum_spatialJetCosts {freq BV BG BH RV RG RH H₀ : ℝ} (hf : 1 ≤ freq)
    {c oldTerm tail : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hLead : ContDiff ℝ ∞ oldTerm)
    (hTail : ContDiff ℝ ∞ tail) (x : Space) :
    let δ₁ := freq⁻¹
    let δ₂ := (freq^2)⁻¹
    let d := oldTerm+tail
    |oldTerm x| ≤ BV*δ₂ → ‖gradient oldTerm x‖ ≤ BG*δ₁ → ‖fderiv ℝ (gradient oldTerm) x‖ ≤ BH →
    |tail x| ≤ RV*δ₂ → ‖gradient tail x‖ ≤ RG*δ₂ → ‖fderiv ℝ (gradient tail) x‖ ≤ RH*δ₁ →
    ‖fderiv ℝ (gradient c) x‖ ≤ H₀ →
    |d x| ≤ (BV+RV)*δ₂ ∧ ‖gradient d x‖ ≤ (BG+RG)*δ₁ ∧
      ‖fderiv ℝ (gradient (c+d)) x‖ ≤ H₀+BH+RH := by
  intro δ₁ δ₂ d hLeadVal hLeadGrad hLeadHess hTailVal hTailGrad hTailHess hH₀
  have hfpos := zero_lt_one.trans_le hf
  have hδ₁ : 0 < δ₁ := inv_pos.mpr hfpos
  have hδ₂ : 0 < δ₂ := inv_pos.mpr (sq_pos_of_pos hfpos)
  have hδ₁₁ : δ₁ ≤ 1 := (inv_le_one₀ hfpos).mpr hf
  have hδ₂₁ : δ₂ ≤ δ₁ := inv_anti₀ hfpos
    (by simpa only [pow_one] using pow_le_pow_right₀ hf (by decide : 1 ≤ 2))
  have hRG : 0 ≤ RG := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hTailGrad) hδ₂
  have hRH : 0 ≤ RH := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hTailHess) hδ₁
  have hdGrad : gradient d = gradient oldTerm+gradient tail :=
    gradient_add_of_differentiable (hLead.differentiable (by simp)) (hTail.differentiable (by simp))
  have hdDiff : Differentiable ℝ d := (hLead.add hTail).differentiable (by simp)
  have hGrad : gradient (c+d) = gradient c+gradient d :=
    gradient_add_of_differentiable (hc.differentiable (by simp)) hdDiff
  have hD (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ (gradient f) x :=
    (smooth_gradient hf).differentiable (by simp) x
  refine ⟨?_,?_,?_⟩
  · change |oldTerm x+tail x| ≤ _
    calc
      _ ≤ BV*δ₂+RV*δ₂ := (abs_add_le _ _).trans (add_le_add hLeadVal hTailVal)
      _ = _ := by ring
  · rw [hdGrad,Pi.add_apply]
    exact ((norm_add_le _ _).trans (add_le_add hLeadGrad
      (hTailGrad.trans (mul_le_mul_of_nonneg_left hδ₂₁ hRG)))).trans_eq (by ring)
  · rw [hGrad,fderiv_add (hD c hc) (hD d (hLead.add hTail)),hdGrad,fderiv_add (hD oldTerm hLead) (hD tail hTail)]
    calc
      _ ≤ H₀+(BH+RH) := (norm_add_le _ _).trans (add_le_add hH₀ ((norm_add_le _ _).trans
        (add_le_add hLeadHess (hTailHess.trans (mul_le_of_le_one_right hRH hδ₁₁)))))
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
