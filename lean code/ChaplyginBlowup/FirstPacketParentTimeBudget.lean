import ChaplyginBlowup.OuterSeedActualFirstRay

/-! Pay the first parent's time and inverse-time parameters on the
original Mach and first-wave scales. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed

private theorem first_packet_time_budget_of_log_bounds
    {μ X T G : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hX : 1 ≤ X)
    (hG : 1 ≤ G)
    (hMach : μ⁻¹ ≤ Real.exp G) (hLogX : Real.log X ≤ G)
    (hLower : (X^(498:ℕ))⁻¹/μ ≤ T) (hUpper : T ≤ 6/μ) :
    1+T+T⁻¹ ≤ Real.exp (506*G) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hForward : T ≤ 6*Real.exp G := hUpper.trans
    (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hMach (by norm_num : (0:ℝ) ≤ 6))
  have hInverse : T⁻¹ ≤ X^(498:ℕ) := calc
    _ ≤ ((X^498)⁻¹/μ)⁻¹ := inv_anti₀ (div_pos (inv_pos.mpr (pow_pos hXp _)) hμ) hLower
    _ = μ*X^498 := by rw [inv_div,div_inv_eq_mul]
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hXp.le _) hμ₁
  have hPower : X^(498:ℕ) ≤ Real.exp (498*G) := calc
    _ = Real.exp ((498:ℝ)*Real.log X) :=
      (Real.exp_log (pow_pos hXp 498)).symm.trans (congrArg Real.exp (Real.log_pow X 498))
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLogX (by norm_num))
  have hRaise : 1 ≤ Real.exp (498*G) ∧ Real.exp G ≤ Real.exp (498*G) :=
    ⟨Real.one_le_exp (by positivity [zero_le_one.trans hG]),
      Real.exp_le_exp.mpr (by linarith only [hG])⟩
  calc
    _ ≤ 8*Real.exp (498*G) := by
      linarith only [hForward,hInverse.trans hPower,hRaise.1,hRaise.2]
    _ ≤ Real.exp (8*G)*Real.exp (498*G) := mul_le_mul_of_nonneg_right
      (by linarith only [hG,Real.add_one_le_exp (8*G)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The original Mach scale and first-window schedule pay the full
time and inverse-time input of the exact-parent inverse estimate. -/
theorem first_packet_parent_time_budget {μ Rm L : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hRm : 0 < Rm) (hL : 1 ≤ L) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let T := S/μ
    let G := 1+(1+Rm)*Real.log (X^L)
    T ≤ 6*X^(-(498:ℝ))/μ → 1+T+T⁻¹ ≤ Real.exp (506*G) := by
  intro X z S T G hWindow
  have hX : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hμ hμ₁
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hRm.le (zero_le_one.trans hL)))
  have hLog : 0 ≤ Real.log (X^L) := Real.log_nonneg (Real.one_le_rpow hX (zero_le_one.trans hL))
  have hG : 1 ≤ G := le_add_of_nonneg_right (mul_nonneg (by linarith only [hRm]) hLog)
  have logMach : Real.log μ⁻¹ = Rm*Real.log (X^L) := by
    rw [Real.log_inv,Real.log_rpow (zero_lt_one.trans_le hX)]
    dsimp only [X]
    rw [Real.log_rpow hμ]
    field_simp [hRm.ne',(zero_lt_one.trans_le hL).ne']
  have hMach : μ⁻¹ ≤ Real.exp G := (Real.log_le_iff_le_exp (inv_pos.mpr hμ)).mp (by
    rw [logMach]
    dsimp only [G]
    nlinarith only [hLog])
  have hLogX : Real.log X ≤ G := calc
    _ ≤ Real.log (X^L) := by
      rw [Real.log_rpow (zero_lt_one.trans_le hX)]
      exact le_mul_of_one_le_left (Real.log_nonneg hX) hL
    _ ≤ _ := by dsimp only [G]; nlinarith only [mul_nonneg hRm.le hLog]
  have hzX : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num
  have hLower : (X^(498:ℕ))⁻¹/μ ≤ T := div_le_div_of_nonneg_right (by
    change (X^498)⁻¹ ≤ ((z^4)^498)⁻¹+6*(z^12*Real.exp (-z/2))
    rw [hzX]
    exact le_add_of_nonneg_right (by positivity)) hμ.le
  exact first_packet_time_budget_of_log_bounds hμ hμ₁ hX hG hMach hLogX hLower
    (hWindow.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right
      (by norm_num : (0:ℝ) ≤ 6) (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num))) hμ.le))

end ChaplyginBlowup.Seed
