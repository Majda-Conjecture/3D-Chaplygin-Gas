import ChaplyginBlowup.OuterScaleWidths

/-! The first geometric renewal has the frame ranges required by the
actual next layer, in the manuscript's original frame scale. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed

theorem first_outer_frame_ranges_of_seed_scale {X κ β : ℝ}
    (hX : 4 ≤ X) (hκ : |κ-1| ≤ 22*(X^4)⁻¹)
    (hβ : β*X^2 ∈ Icc (1/2) 2) :
    κ ∈ Icc (1/2) 2 ∧ β*(outerFrameScale (X^(1/4:ℝ)) 1)^2 ∈ Icc (1/2) 2 := by
  have hPow : (4:ℝ)^4 ≤ X^4 := pow_le_pow_left₀ (by norm_num) hX 4
  have hErr : 22*(X^4)⁻¹ ≤ (1:ℝ)/2 :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0:ℝ) < 4^4) hPow)
      (by norm_num : (0:ℝ) ≤ 22)).trans (by norm_num)
  have hFrame : outerFrameScale (X^(1/4:ℝ)) 1 = X := by
    change (X^(1/4:ℝ))^4 = X
    rw [← Real.rpow_natCast,← Real.rpow_mul ((by norm_num : (0:ℝ) ≤ 4).trans hX)]
    norm_num
  exact ⟨⟨by linarith only [(abs_le.mp (hκ.trans hErr)).1],
    by linarith only [(abs_le.mp (hκ.trans hErr)).2]⟩,by simpa only [hFrame] using hβ⟩

end ChaplyginBlowup.Seed
