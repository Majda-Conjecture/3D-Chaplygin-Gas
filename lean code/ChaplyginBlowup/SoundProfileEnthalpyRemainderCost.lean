import ChaplyginBlowup.SoundProfileFirstAcousticHessian

/-! Pay the actual slow remainder and the lower-order sound-speed
products in the signed enthalpy estimate. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open ContinuousLinearMap

set_option maxHeartbeats 7200000 in
theorem firstAcousticHessian_remainder_le {freq c d Cc Cd Cgrad Dgrad Cmax R₂ Rr : ℝ}
    (hf : 1 ≤ freq) (Re Er Hd : Space →L[ℝ] Space) (gc gd : Space)
    (hc : |c| ≤ Cc) (hgc : ‖gc‖ ≤ Cgrad) (hHd : ‖Hd‖ ≤ Cmax)
    (hCd : 0 ≤ Cd) (hDgrad : 0 ≤ Dgrad) :
    let δ₁ := freq⁻¹
    let δ₂ := (freq^2)⁻¹
    let δ := δ₁+δ₂
    |d| ≤ Cd*δ₂ → ‖gd‖ ≤ Dgrad*δ₁ → ‖Re‖ ≤ R₂*δ →
    ∀ (R : Space →L[ℝ] Space), ‖R‖ ≤ Rr*δ →
    ‖Er‖ ≤ |c| * (‖Re‖+‖R‖)+|d| * ‖Hd‖+‖gd‖*‖gc‖+‖gc+gd‖*‖gd‖ →
    ‖Er‖ ≤ (Cc*(R₂+Rr)+Cd*Cmax+2*Cgrad*Dgrad+Dgrad^2)*δ := by
  intro δ₁ δ₂ δ hd hdg hRe R hR hError
  have hδ₁ : 0 ≤ δ₁ := inv_nonneg.mpr (zero_le_one.trans hf)
  have hδ₂ : 0 ≤ δ₂ := inv_nonneg.mpr (sq_nonneg _)
  have hδ₁δ : δ₁ ≤ δ := le_add_of_nonneg_right hδ₂
  have hδ₂δ : δ₂ ≤ δ := le_add_of_nonneg_left hδ₁
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans hc
  have hCmax : 0 ≤ Cmax := (norm_nonneg _).trans hHd
  have hCgrad : 0 ≤ Cgrad := (norm_nonneg _).trans hgc
  have hPrimary : |c| * (‖Re‖+‖R‖) ≤ (Cc*(R₂+Rr))*δ := by
    calc
      _ ≤ Cc*(R₂*δ+Rr*δ) := mul_le_mul hc (add_le_add hRe hR)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hCc
      _ = _ := by ring
  have hValue : |d| * ‖Hd‖ ≤ (Cd*Cmax)*δ := by
    calc
      _ ≤ (Cd*δ₂)*Cmax := mul_le_mul hd hHd (norm_nonneg _) (mul_nonneg hCd hδ₂)
      _ = (Cd*Cmax)*δ₂ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ₂δ (mul_nonneg hCd hCmax)
  have hGrad : ‖gd‖*‖gc‖ ≤ (Cgrad*Dgrad)*δ₁ :=
    (mul_le_mul hdg hgc (norm_nonneg _) (mul_nonneg hDgrad hδ₁)).trans_eq (by ring)
  have hSum : ‖gc+gd‖ ≤ Cgrad+Dgrad*δ₁ := (norm_add_le _ _).trans (add_le_add hgc hdg)
  have hSquare : δ₁^2 = δ₂ := by dsimp only [δ₁,δ₂]; rw [inv_pow]
  have hMixed : ‖gc+gd‖*‖gd‖ ≤ (Cgrad*Dgrad)*δ₁+Dgrad^2*δ₂ := by
    calc
      _ ≤ (Cgrad+Dgrad*δ₁)*(Dgrad*δ₁) := mul_le_mul hSum hdg (norm_nonneg _)
        (add_nonneg hCgrad (mul_nonneg hDgrad hδ₁))
      _ = (Cgrad*Dgrad)*δ₁+Dgrad^2*δ₁^2 := by ring
      _ = _ := by rw [hSquare]
  have hGrad' := hGrad.trans (mul_le_mul_of_nonneg_left hδ₁δ (mul_nonneg hCgrad hDgrad))
  have hMixed' := hMixed.trans (add_le_add (mul_le_mul_of_nonneg_left hδ₁δ (mul_nonneg hCgrad hDgrad))
    (mul_le_mul_of_nonneg_left hδ₂δ (sq_nonneg Dgrad)))
  exact (hError.trans (add_le_add (add_le_add (add_le_add hPrimary hValue) hGrad') hMixed')).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
