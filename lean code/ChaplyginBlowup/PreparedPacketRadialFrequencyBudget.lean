import ChaplyginBlowup.PreparedPacketRadialMargins

/-! Pay the two radial error terms by one explicit frequency threshold.
The transported packet and the mean tail retain their own integral factors. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

/-- The finite error costs and exact radial factors are chosen before the
frequency. The leading-wave geometric budget remains separate. -/
theorem preparedPacket_radialErrors_of_frequency
    {T a R r E₀ M₀ ε freq : ℝ} (hE : 0 ≤ E₀) (hM : 0 ≤ M₀)
    (hε : 0 < ε) (hf : 1 ≤ freq) :
    let W := (ENNReal.ofReal T)^(3/4:ℝ)
    let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    8*(E₀*Bpkt.toReal+M₀*Btail.toReal)/ε ≤ freq →
    ENNReal.ofReal (E₀*freq⁻¹)*Bpkt+
      ENNReal.ofReal (M₀*(freq^2)⁻¹)*Btail ≤ ENNReal.ofReal (ε/8) := by
  intro W Bpkt Btail hPay
  have hPacket : Bpkt ≠ ⊤ := by dsimp only [Bpkt,W]; finiteness
  have hTail : Btail ≠ ⊤ := by dsimp only [Btail,W]; finiteness
  have hInv : (freq^2)⁻¹ ≤ freq⁻¹ :=
    inv_anti₀ (zero_lt_one.trans_le hf)
      (by simpa only [pow_one] using pow_le_pow_right₀ hf (by decide : (1:ℕ) ≤ 2))
  have hBudget : E₀*Bpkt.toReal+M₀*Btail.toReal ≤ (ε/8)*freq := by
    linarith only [(div_le_iff₀ hε).mp hPay]
  have hReal : E₀*freq⁻¹*Bpkt.toReal+M₀*(freq^2)⁻¹*Btail.toReal ≤ ε/8 := calc
    _ ≤ E₀*freq⁻¹*Bpkt.toReal+M₀*freq⁻¹*Btail.toReal :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hInv hM) ENNReal.toReal_nonneg)
    _ = (E₀*Bpkt.toReal+M₀*Btail.toReal)*freq⁻¹ := by ring
    _ ≤ (ε/8)*freq*freq⁻¹ :=
      mul_le_mul_of_nonneg_right hBudget (inv_nonneg.mpr (zero_le_one.trans hf))
    _ = ε/8 := by rw [mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans_le hf).ne',mul_one]
  simpa only [ENNReal.ofReal_add
    (show 0 ≤ E₀*freq⁻¹*Bpkt.toReal by positivity)
    (show 0 ≤ M₀*(freq^2)⁻¹*Btail.toReal by positivity),
    ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hPacket,ENNReal.ofReal_toReal hTail] using ENNReal.ofReal_le_ofReal hReal

end ChaplyginBlowup.Acoustic
