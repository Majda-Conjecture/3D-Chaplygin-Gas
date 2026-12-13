import ChaplyginBlowup.PreparedPacketCorrectionSpatialEnvelope
import ChaplyginBlowup.PreparedPacketRadialIncrement

/-! The original radial increment consists of the actual packet
indicator, its exterior mean tail, and the same Newton correction tail. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

private theorem spatialIndicator_integral (R : ℝ) (hR : 0 ≤ R) :
    let χ := (Iio R).indicator (fun _ : ℝ => (1:ℝ))
    IntegrableOn χ (Ioi (0:ℝ)) ∧ (∫ r in Ioi (0:ℝ), χ r) = R := by
  intro χ
  constructor
  · apply (integrable_indicator_iff measurableSet_Iio).2
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  · rw [show χ = (Iio R).indicator (1 : ℝ → ℝ) from rfl,
      integral_indicator_one measurableSet_Iio,measureReal_def,
      Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal hR]

set_option maxHeartbeats 16000000 in
/-- Keep the original three radial terms for the gradient difference of
the selected exact child and its physical parent on the whole closed window. -/
theorem preparedPacket_spatialRadialIncrement_of_actual_fields
    {T Tbudget a Rmean Rcorr Rpacket A M k : ℝ}
    (ha : 1 < a) (hMean : 0 < Rmean) (hCorr : 0 < Rcorr) (hPacket : 0 < Rpacket)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hk : 0 ≤ k)
    (ζ : Icc (0:ℝ) T → Space → AcousticFibre) (hDiff : ∀ t, Differentiable ℝ (ζ t))
    {vOld vA vNew : SpaceTime → Space} {cOld cA cNew : SpaceTime → ℝ}
    (hField : ∀ (t : Icc (0:ℝ) T) x,
      (ζ t x).fst = cNew (t,x)-cA (t,x) ∧ (ζ t x).snd = vNew (t,x)-vA (t,x))
    (hWord : ∀ i : Fin 3, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a Rcorr x*‖orderedDerivative [axis i] (ζ t) x‖ ≤ k)
    (hApprox : ∀ t : Icc (0:ℝ) T,
      Differentiable ℝ (fun y => cA (t,y)-cOld (t,y)) ∧ Differentiable ℝ (fun y => vA (t,y)-vOld (t,y))) :
    let gradient (t : Icc (0:ℝ) T) (x : Space) :=
      ‖fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x‖+‖fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x‖
    (∀ t x, ‖x‖ ≤ Rpacket → gradient t x ≤ A) →
    (∀ t x, Rpacket < ‖x‖ → gradient t x ≤ M*radialPowerEnvelope a Rmean ‖x‖) →
    let χ := (Iio (2*Rpacket)).indicator (fun _ : ℝ => (1:ℝ))
    let b (r : ℝ) := A*χ r+M*radialPowerEnvelope a Rmean r+(6*k)*radialPowerEnvelope a Rcorr r
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let budget (F : ℝ → ℝ) := eLpNorm F 1 μ+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm F 4 μ
    let powerCost (R : ℝ) := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      (ENNReal.ofReal Tbudget)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    Measurable b ∧ AntitoneOn b (Ioi 0) ∧ (∀ r, 0 ≤ b r) ∧ IntegrableOn b (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), b r) =
      A*(2*Rpacket)+M*(Rmean*(1+(a-1)⁻¹))+(6*k)*(Rcorr*(1+(a-1)⁻¹)) ∧
    budget b ≤ ENNReal.ofReal A*(ENNReal.ofReal (2*Rpacket)+
      (ENNReal.ofReal Tbudget)^(3/4:ℝ)*(ENNReal.ofReal (2*Rpacket))^(1/4:ℝ))+
      ENNReal.ofReal M*powerCost Rmean+ENNReal.ofReal (6*k)*powerCost Rcorr ∧
    ∀ (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
        ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ b ‖x‖ := by
  intro gradient hInside hOutside χ b μ budget powerCost
  let B (r : ℝ) := A*χ r+M*radialPowerEnvelope a Rmean r
  have hBform : B = A • χ + M • radialPowerEnvelope a Rmean := by
    funext r
    simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hB :=
    preparedPacket_radialIncrement_budget (T := Tbudget) (W := 2*Rpacket) ha hMean hA hM 0
      measurable_zero (fun _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  have hBM : Measurable B := by simpa only [hBform, χ, zero_add] using hB.1
  have hBA : AntitoneOn B (Ioi 0) := by simpa only [hBform, χ, zero_add] using hB.2.1
  have hB₀ : ∀ r, 0 ≤ B r := by simpa only [hBform, χ, zero_add] using hB.2.2.1
  have hBbudget : budget B ≤ ENNReal.ofReal A*(ENNReal.ofReal (2*Rpacket)+
      (ENNReal.ofReal Tbudget)^(3/4:ℝ)*(ENNReal.ofReal (2*Rpacket))^(1/4:ℝ))+
      ENNReal.ofReal M*powerCost Rmean := by
    simpa only [hBform, χ, zero_add,eLpNorm_zero,mul_zero,add_zero] using hB.2.2.2
  have hInd := spatialIndicator_integral (2*Rpacket) (by positivity)
  have hPower := radialPowerEnvelope_moment (p := 1) (a := a) hMean (by simpa only [mul_one] using ha)
  have hPowerI : IntegrableOn (radialPowerEnvelope a Rmean) (Ioi 0) := by
    simpa only [Real.rpow_one] using hPower.1
  have hPowerEq : (∫ r in Ioi (0:ℝ), radialPowerEnvelope a Rmean r) = Rmean*(1+(a-1)⁻¹) := by
    simpa only [Real.rpow_one,mul_one] using hPower.2
  have hBI : IntegrableOn B (Ioi 0) := (hInd.1.const_mul A).add (hPowerI.const_mul M)
  have hBEq : (∫ r in Ioi (0:ℝ), B r) = A*(2*Rpacket)+M*(Rmean*(1+(a-1)⁻¹)) := by
    change (∫ r in Ioi (0:ℝ), A*χ r+M*radialPowerEnvelope a Rmean r) = _
    rw [integral_add (hInd.1.const_mul A) (hPowerI.const_mul M),integral_const_mul,
      integral_const_mul,hInd.2,hPowerEq]
  have hByPoint (t : Icc (0:ℝ) T) x : gradient t x ≤ B ‖x‖ := by
    by_cases h : ‖x‖ ≤ Rpacket
    · have hx : ‖x‖ ∈ Iio (2*Rpacket) := h.trans_lt (by linarith only [hPacket])
      have hχ : χ ‖x‖ = 1 := indicator_of_mem hx _
      have hPos := mul_nonneg hM (radialPowerEnvelope_pos a Rmean ‖x‖).le
      exact (hInside t x h).trans (by dsimp only [B]; rw [hχ,mul_one]; exact le_add_of_nonneg_right hPos)
    · exact (hOutside t x (lt_of_not_ge h)).trans (le_add_of_nonneg_left
        (mul_nonneg hA (indicator_nonneg (fun _ _ => zero_le_one) _)))
  obtain ⟨hbM,hbA,hb₀,hbI,hbEq,hPoint⟩ :=
    preparedPacket_correctedGradient_radialEnvelope ha hCorr hk ζ hDiff hField hWord
      B hBM hB₀ hBA hBI (fun t => ⟨(hApprox t).1,(hApprox t).2,hByPoint t⟩)
  have hK : 0 ≤ 6*k := mul_nonneg (by norm_num) hk
  have hSecond :=
    preparedPacket_radialIncrement_budget (T := Tbudget) (W := 0) (A := 0) ha hCorr le_rfl hK B hBM hBA hB₀
  have hbform : b = B + (6*k) • radialPowerEnvelope a Rcorr := by
    funext r
    simp only [b, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hPay : budget b ≤ budget B+ENNReal.ofReal (6*k)*powerCost Rcorr := by
    simpa only [hbform, zero_smul,zero_add,ENNReal.ofReal_zero,zero_mul,add_zero] using hSecond.2.2.2
  refine ⟨hbM,hbA,hb₀,hbI,?_,hPay.trans (add_le_add hBbudget le_rfl),hPoint⟩
  exact hbEq.trans (by rw [hBEq])

end ChaplyginBlowup.Acoustic
