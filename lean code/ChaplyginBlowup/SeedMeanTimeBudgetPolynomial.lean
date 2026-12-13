import ChaplyginBlowup.SeedMeanIntegrandPositiveTime
noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Uniform in the background budget, with an exponent independent of
both the time order and the number of terms in the angular mean. -/
theorem fastProfileTimeBudget_le_quartic (n : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    fastProfileTimeBudget n H ≤ fastProfileTimeBudget n 1*H^4 := by
  let J := innerSL ℝ (E := Space)
  let L := lsmul ℝ ℝ (E := Space)
  let L₀ := lsmul ℝ ℝ (E := ℝ)
  let s := (2:ℝ)^n
  let b := max 1 (s*‖J‖)
  have hh := zero_le_one.trans hH
  have s₀ : 0 ≤ s := by dsimp [s]; positivity
  have b₀ : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  have h₂ : H ≤ H^2 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hH hh
  have h₃ : H^3 ≤ H^4 := by
    calc
      H^3 = H^3*1 := (mul_one _).symm
      _ ≤ H^3*H := mul_le_mul_of_nonneg_left hH (pow_nonneg hh _)
      _ = H^4 := (pow_succ H 3).symm
  have hB : max H (s*‖J‖*H^2) ≤ b*H^2 := max_le
    (h₂.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (s*‖J‖)) (sq_nonneg H)))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg H))
  have lead := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh.trans (le_max_left _ _)) hB 2)
    (mul_nonneg s₀ (norm_nonneg L))
  have term (a b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b') :
      s*(a*(s*(b'*H*H))*H) ≤ (s*(a*(s*b')))*H^4 := by
    calc
      _ = (s*(a*(s*b')))*H^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have leading : s*‖L‖*(max H (s*‖J‖*H^2))^2 ≤ (s*‖L‖*b^2)*H^4 := by
    calc
      _ ≤ s*‖L‖*(b*H^2)^2 := lead
      _ = _ := by ring
  change s*‖L‖*(max H (s*‖J‖*H^2))^2+
    s*(‖L.flip‖*(s*(‖L.flip‖*H*H))*H)+s*(‖L₀‖*(s*(‖J‖*H*H))*H)+
    s*(‖J‖*(s*(‖L.flip‖*H*H))*H) ≤ _
  simpa only [fastProfileTimeBudget,s,b,J,L,L₀,one_pow,mul_one,add_mul] using
    add_le_add (add_le_add (add_le_add leading (term _ _ (norm_nonneg L.flip) (norm_nonneg L.flip)))
      (term _ _ (norm_nonneg L₀) (norm_nonneg J))) (term _ _ (norm_nonneg J) (norm_nonneg L.flip))

theorem meanProfileTimeBudget_le_quartic (k n : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    meanProfileTimeBudget k n H ≤ meanProfileTimeBudget k n 1*H^4 := by
  unfold meanProfileTimeBudget
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fastProfileTimeBudget_le_quartic n hH) (by positivity)

end ChaplyginBlowup.Seed
