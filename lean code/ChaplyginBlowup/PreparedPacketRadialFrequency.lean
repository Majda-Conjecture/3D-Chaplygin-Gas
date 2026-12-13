import ChaplyginBlowup.PreparedPacketRadialMargins
import ChaplyginBlowup.ManuscriptPacketFrequencyPayment

/-! Pay the two actual radial error terms by the shared logarithmic
frequency threshold, preserving their different decay powers. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_radialRemainder_lt_eighth_of_logCost
    {T a R r E M ε Ξ U Λ freq : ℝ} (hT : 0 ≤ T) (ha : 1 < a) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hM : 0 ≤ M) (hε : 0 < ε) (hΞ : 1 ≤ Ξ) (hf : 1 ≤ freq) :
    let P := 2*r+T^(3/4:ℝ)*(2*r)^(1/4:ℝ)
    let Q := R*(1+(a-1)⁻¹)+T^(3/4:ℝ)*(R*(1+(4*a-1)⁻¹))^(1/4:ℝ)
    E*P+M*Q ≤ Real.exp (U*Ξ) → Real.log (ε/8)⁻¹ ≤ Λ*Ξ →
    (1+U+Λ)*Ξ ≤ Real.log freq →
    ENNReal.ofReal (E*freq⁻¹)*(ENNReal.ofReal (2*r)+
      (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ))+
    ENNReal.ofReal (M*(freq^2)⁻¹)*(ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      (ENNReal.ofReal T)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))) < ENNReal.ofReal (ε/8) := by
  intro P Q hCost hInv hLog
  have hf₀ := zero_lt_one.trans_le hf
  have ha₁ : 0 < a-1 := sub_pos.mpr ha
  have ha₄ : 0 < 4*a-1 := by linarith only [ha]
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hPow : (freq^2)⁻¹ ≤ freq⁻¹ := inv_anti₀ hf₀
    (by simpa only [pow_one] using pow_le_pow_right₀ hf (by decide : 1 ≤ 2))
  have hPay := packetFrequency_strict_margin (C := 1) (D := U) (E := Λ) (p := 1)
    zero_lt_one hΞ zero_lt_one (div_pos hε (by norm_num)) hf₀ hInv
    (by simpa only [Real.log_one,max_self,add_zero,div_one,add_assoc] using hLog)
  simp only [one_mul,Real.rpow_neg_one] at hPay
  have hReal : (E*freq⁻¹)*P+(M*(freq^2)⁻¹)*Q < ε/8 := by
    calc
      _ ≤ (E*freq⁻¹)*P+(M*freq⁻¹)*Q :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hM) hQ)
      _ = (E*P+M*Q)*freq⁻¹ := by ring
      _ ≤ Real.exp (U*Ξ)*freq⁻¹ := mul_le_mul_of_nonneg_right hCost (inv_nonneg.mpr hf₀.le)
      _ < ε/8 := hPay
  have hP' : ENNReal.ofReal P = ENNReal.ofReal (2*r)+
      (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ) := by
    have hr' : 0 ≤ 2*r := by positivity
    dsimp only [P]
    rw [ENNReal.ofReal_add hr' (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hT _),
      ← ENNReal.ofReal_rpow_of_nonneg hT (by norm_num),← ENNReal.ofReal_rpow_of_nonneg hr' (by norm_num)]
  have hQ' : ENNReal.ofReal Q = ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      (ENNReal.ofReal T)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ)) := by
    dsimp only [Q]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hT _),
      ← ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)]
  have hE' : 0 ≤ E*freq⁻¹ := by positivity
  have hM' : 0 ≤ M*(freq^2)⁻¹ := by positivity
  have h := (ENNReal.ofReal_lt_ofReal_iff (div_pos hε (by norm_num))).mpr hReal
  rw [ENNReal.ofReal_add (mul_nonneg hE' hP) (mul_nonneg hM' hQ),ENNReal.ofReal_mul hE',
    ENNReal.ofReal_mul hM',hP',hQ'] at h
  exact h

end ChaplyginBlowup.Acoustic
