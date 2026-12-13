import ChaplyginBlowup.FirstPacketActualParentLowParameter

/-! The actual mean radius, including the retained physical weight radius,
has an explicit logarithmic cost before the first packet order is chosen. -/

noncomputable section
namespace ChaplyginBlowup.Seed

theorem first_packet_mean_radius_le_exp_at_scale
    {μ Rm L Bparent : ℝ} (hμ : 0 < μ) (hRm : 0 < Rm) (hL : 1 ≤ L) (hB : 0 ≤ Bparent) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let G := 1+(1+Rm)*Real.log (X^L)
    let Cradius := 4*(Rm*L+9034)+45*Bparent*(1+4*(1+Rm)*L)
    1 ≤ X → max (μ⁻¹*X^(9034:ℕ)) ((Real.exp (Bparent*G))^45) ≤ Real.exp (Cradius*z) := by
  intro X z G Cradius hX
  have scale : 1 ≤ z ∧ z^4 = X := by
    refine ⟨Real.one_le_rpow hX (by norm_num),?_⟩
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num
  have logMach : -Real.log μ = (Rm*L)*Real.log X := by
    dsimp only [X]
    rw [Real.log_rpow hμ]
    field_simp [hRm.ne',(zero_lt_one.trans_le hL).ne']
  have logX : Real.log X ≤ 4*z := by
    rw [← scale.2,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le scale.1)]
  have costs : 4*(Rm*L+9034) ≤ Cradius ∧ 45*Bparent*(1+4*(1+Rm)*L) ≤ Cradius :=
    ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩
  have weighted : μ⁻¹*X^(9034:ℕ) ≤ Real.exp (Cradius*z) := by
    rw [← Real.exp_log (mul_pos (inv_pos.mpr hμ) (pow_pos (zero_lt_one.trans_le hX) 9034))]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (inv_ne_zero hμ.ne') (pow_ne_zero _ (zero_lt_one.trans_le hX).ne'),
      Real.log_inv,Real.log_pow,logMach]
    norm_num only [Nat.cast_ofNat]
    calc
      _ = (Rm*L+9034)*Real.log X := by ring
      _ ≤ (Rm*L+9034)*(4*z) := mul_le_mul_of_nonneg_left logX (by positivity)
      _ = (4*(Rm*L+9034))*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right costs.1 (zero_le_one.trans scale.1)
  exact max_le weighted (by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ = (45*Bparent)*G := by norm_num only [Nat.cast_ofNat]; ring
      _ ≤ (45*Bparent)*((1+4*(1+Rm)*L)*z) := mul_le_mul_of_nonneg_left
        (first_packet_logarithmic_scale_le hRm.le (zero_le_one.trans hL) scale.1 scale.2)
        (mul_nonneg (by norm_num) hB)
      _ = (45*Bparent*(1+4*(1+Rm)*L))*z := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right costs.2 (zero_le_one.trans scale.1))

end ChaplyginBlowup.Seed
