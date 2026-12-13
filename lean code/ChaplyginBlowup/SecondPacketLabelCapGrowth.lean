import ChaplyginBlowup.FirstChildSecondAmplitudeLabelBounds

/-! The fixed low-order label cost grows on the previous parent's
derivative scale, strictly below the second packet's cutoff scale. -/

noncomputable section
namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 7000000 in
theorem second_packet_history_label_cap_growth
    {μ z Cnext : ℝ} (hz : 1 ≤ z) (hμ : 0 < μ) (hCnext : 0 ≤ Cnext)
    (mach : μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4)) (CH : ℝ) :
    let C := secondPacketHistoryActionConstant CH
    let D := 2+3*((3:ℝ)^16*Cnext)
    let A := 3+16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1))
    1 ≤ A ∧ 0 ≤ D ∧ secondPacketHistoryLabelCap μ z Cnext CH ≤ A*Real.exp (D*z^(7/4:ℝ)) := by
  intro C D A
  let F := z^(7/4:ℝ)
  let c := (3:ℝ)^16*Cnext
  let J := 36*Real.exp (c*F)
  let K := 1+8*(C+1)*(4*C*(C+1)+1)
  let B := secondPacketLowCoefficientCap μ z Cnext
  have zp : 0 < z := zero_lt_one.trans_le hz
  have hp : 0 ≤ F := Real.rpow_nonneg zp.le _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hC : 0 ≤ C := by unfold C secondPacketHistoryActionConstant; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 2 ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) hc)
  have hA : 1 ≤ A := by change 1 ≤ 3+16*37^3*K; linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 16*37^3) hK]
  have hj : secondPacketLowCoefficientCap μ z Cnext = 4*(1+μ⁻¹)^2*(1+J)^3 := by
    have scale : (outerFastScale z 2)^(7/16:ℝ) = F := by
      change ((z^2)^2)^(7/16:ℝ) = F
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul zp.le]
      norm_num [F]
    simp only [secondPacketLowCoefficientCap,J,c,scale,mul_assoc]
  have mu : 1+μ⁻¹ ≤ 2*Real.exp F := by
    have ratio : z^(3/2:ℝ)/4 ≤ F :=
      (div_le_self (Real.rpow_nonneg zp.le _) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))
    have le := add_le_add (Real.one_le_exp hp) (mach.trans (Real.exp_le_exp.mpr ratio))
    linarith only [le]
  have jet : 1+J ≤ 37*Real.exp (c*F) := by
    dsimp only [J]
    linarith only [Real.one_le_exp (mul_nonneg hc hp)]
  have poly : B ≤ 16*(37:ℝ)^3*Real.exp (D*F) := calc
    _ = 4*(1+μ⁻¹)^2*(1+J)^3 := hj
    _ ≤ 4*(2*Real.exp F)^2*(37*Real.exp (c*F))^3 := by
      have hi : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
      have hJ : 0 ≤ J := by dsimp only [J]; positivity
      gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
      change 4*(2^2*Real.exp (2*F))*(37^3*Real.exp (3*(c*F))) = _
      rw [show 4*((2:ℝ)^2*Real.exp (2*F))*((37:ℝ)^3*Real.exp (3*(c*F))) =
          16*37^3*(Real.exp (2*F)*Real.exp (3*(c*F))) by ring,← Real.exp_add]
      rw [show 2*F+3*(c*F) = D*F by change _ = (2+3*c)*F; ring]
  have hDF : 0 ≤ D*F := mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans hD) hp
  have ez : Real.exp z ≤ Real.exp (D*F) := by
    apply Real.exp_le_exp.mpr
    calc
      z = z^(1:ℝ) := (Real.rpow_one z).symm
      _ ≤ F := Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
      _ ≤ D*F := le_mul_of_one_le_left hp (one_le_two.trans hD)
  refine ⟨hA,(by norm_num : (0:ℝ) ≤ 2).trans hD,?_⟩
  change 2+B*K+Real.exp z ≤ A*Real.exp (D*F)
  calc
    _ ≤ 2*Real.exp (D*F)+(16*37^3*Real.exp (D*F))*K+Real.exp (D*F) :=
      add_le_add (add_le_add (le_mul_of_one_le_right zero_le_two (Real.one_le_exp hDF))
        (mul_le_mul_of_nonneg_right poly hK)) ez
    _ = _ := by dsimp only [A]; ring

end ChaplyginBlowup.Seed
