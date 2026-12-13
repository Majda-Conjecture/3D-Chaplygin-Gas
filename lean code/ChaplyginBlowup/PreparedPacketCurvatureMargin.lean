import ChaplyginBlowup.PhysicalJacobiCoercivityData

/-! The prepared packet's effective curvature and integrated mass
residual leave the two quantitative margins used by the right inverse. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_curvature_margin {T η K Rγ : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη₈ : η < 1/8) (hK : 0 ≤ K)
    (hMass : Rγ ≤ η) (hCurvature : K*T^2/Real.pi^2 ≤ 1-3*η) :
    2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp Rγ ∧ (T/Real.pi)*Real.exp (Rγ/2) ≤ T := by
  have hη₁ : 0 < 1-η := by linarith only [hη₈]
  have hK₀ : 0 ≤ K*T^2/Real.pi^2 := by positivity
  have hExp : Real.exp η ≤ (1-η)⁻¹ := by
    have hLo : 1-η ≤ Real.exp (-η) := by
      linarith only [Real.add_one_le_exp (-η)]
    rw [Real.exp_neg] at hLo
    rw [← one_div]
    apply (le_div_iff₀ hη₁).mpr
    have h := mul_le_mul_of_nonneg_left hLo (Real.exp_nonneg η)
    rw [mul_inv_cancel₀ (Real.exp_pos η).ne'] at h
    exact h
  have hBound : (K*T^2/Real.pi^2)*Real.exp Rγ ≤ (1-3*η)/(1-η) := by
    rw [div_eq_mul_inv (1-3*η) (1-η)]
    exact mul_le_mul hCurvature ((Real.exp_le_exp.mpr hMass).trans hExp) (Real.exp_nonneg _) (hK₀.trans hCurvature)
  have hFrac : (1-3*η)/(1-η) ≤ 1-2*η := by
    exact (div_le_iff₀ hη₁).mpr (by nlinarith only [sq_nonneg η])
  have hUpper : Real.exp (Rγ/2) ≤ Real.pi := by
    have hHalf : Rγ/2 ≤ η := by linarith only [hMass,hη]
    have hRecip : (1-η)⁻¹ ≤ 3 := by
      rw [← one_div]
      exact (div_le_iff₀ hη₁).mpr (by linarith only [hη₈])
    exact (Real.exp_le_exp.mpr hHalf).trans (hExp.trans (hRecip.trans Real.pi_gt_three.le))
  refine ⟨?_,?_⟩
  · linarith only [hBound.trans hFrac]
  · calc
      _ ≤ (T/Real.pi)*Real.pi := mul_le_mul_of_nonneg_left hUpper (div_nonneg hT Real.pi_pos.le)
      _ = T := div_mul_cancel₀ T Real.pi_ne_zero

end ChaplyginBlowup.Acoustic
