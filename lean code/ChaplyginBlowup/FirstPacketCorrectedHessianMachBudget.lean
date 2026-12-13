import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same quarter-frequency gate pays the sound Hessian change due
to the Newton correction. The estimate is both in physical size and
after multiplication by the Jacobi time factor. -/

noncomputable section

namespace ChaplyginBlowup.Seed

theorem first_packet_newton_hessian_error_at_mach
    {μ Y freq Kerr err T : ℝ} (hμ : 0 < μ)
    (hY : 2 ≤ Y) (hFreq : Y^4 = freq) (hMach : μ⁻¹ ≤ Y)
    (hK : 0 ≤ Kerr) (hKY : Kerr ≤ Y) (hErr : 0 ≤ err)
    (hAccuracy : 6*err ≤ Y/freq^2) (hT : 0 ≤ T) (hTY : T ≤ Y) :
    let loss := (16*Kerr+18)*err
    loss ≤ μ^2 ∧ loss*T^2/Real.pi^2 ≤ Y⁻¹ := by
  intro loss
  have hY₁ := one_le_two.trans hY
  have hY₀ := zero_lt_one.trans_le hY₁
  have hInv₀ := inv_nonneg.mpr hY₀.le
  have hInv₁ := inv_le_one_of_one_le₀ hY₁
  have hInvMu : Y⁻¹ ≤ μ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hμ) hMach
  have hTime := pow_le_pow_left₀ hT hTY 2
  have hAcc : err ≤ (Y⁻¹)^7/6 := calc
    _ ≤ (Y/freq^2)/6 := (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
      ((mul_comm err 6).le.trans hAccuracy)
    _ = _ := by rw [← hFreq]; field_simp [hY₀.ne'] <;> ring
  have hInvHalf : Y⁻¹ ≤ (1:ℝ)/2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) hY
  have hInvCube : (Y⁻¹)^3 ≤ (1:ℝ)/8 :=
    (pow_le_pow_left₀ hInv₀ hInvHalf 3).trans_eq (by norm_num)
  have hLoss : loss ≤ (Y⁻¹)^3 := calc
    _ ≤ (25*Y)*((Y⁻¹)^7/6) := mul_le_mul (by linarith only [hKY,hY]) hAcc hErr (by positivity)
    _ = ((25:ℝ)/6)*(Y⁻¹)^6 := by field_simp [hY₀.ne'] <;> ring
    _ = (Y⁻¹)^3*(((25:ℝ)/6)*(Y⁻¹)^3) := by ring
    _ ≤ (Y⁻¹)^3 := mul_le_of_le_one_right (pow_nonneg hInv₀ _)
      ((mul_le_mul_of_nonneg_left hInvCube (by norm_num : (0:ℝ) ≤ 25/6)).trans (by norm_num))
  have hπ : 1 ≤ Real.pi^2 := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le)
  constructor
  · exact hLoss.trans ((pow_le_pow_of_le_one hInv₀ hInv₁ (by decide : 2 ≤ 3)).trans
      (pow_le_pow_left₀ hInv₀ hInvMu 2))
  · calc
      _ ≤ loss*T^2 := div_le_self (by dsimp only [loss]; positivity) hπ
      _ ≤ (Y⁻¹)^3*Y^2 := mul_le_mul hLoss hTime (sq_nonneg _) (pow_nonneg hInv₀ _)
      _ = _ := by field_simp [hY₀.ne'] <;> ring

end ChaplyginBlowup.Seed
