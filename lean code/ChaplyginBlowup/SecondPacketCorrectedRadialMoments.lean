import ChaplyginBlowup.OuterPacketMomentAtFrequency
import ChaplyginBlowup.OuterRadialPacketMoments
import ChaplyginBlowup.SecondPacketScheduledHistoryCost

/-! The second packet's spatial gradient envelope keeps its transport radius,
mean radius and Newton radius when taking the two original radial moments. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 10000000 in
theorem eventually_second_packet_corrected_radial_moments
    (C Ecoef Mcoef Rcoef : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Rpacket Rmean Rcorr A E M Dq : ℝ} {N : ℕ},
      0 ≤ μ → μ ≤ 1 →
      0 < Rpacket → 0 < Rmean → 0 < Rcorr →
      2*Rpacket ≤ Real.exp (-7*z^2) →
      Rmean ≤ Real.exp (Rcoef*z^2) → Rcorr ≤ Real.exp (Rcoef*z^2) →
      A ∈ Icc 0 (C*μ*Real.exp (z^2)) →
      E ∈ Icc 0 (Real.exp (Ecoef*z^2)) → M ∈ Icc 0 (Real.exp (Mcoef*z^2)) →
      Dq+4 ≤ (N:ℝ) →
      let f := outerLayerFrequency z 1
      let b (r : ℝ) := (Iio (2*Rpacket)).indicator (fun _ : ℝ => A+E/f) r+
        (M/f^2)*radialPowerEnvelope (5/4) Rmean r+
        (6*f^(-(N:ℝ)+Dq))*radialPowerEnvelope (5/4) Rcorr r
      let ν := (volume : Measure ℝ).restrict (Ioi 0)
      let K := (5*(C+3))*Real.exp (-(1/2:ℝ)*z^2)
      IntegrableOn b (Ioi 0) ∧
        eLpNorm b 1 ν ≤ ENNReal.ofReal K ∧ eLpNorm b 4 ν ≤ ENNReal.ofReal K := by
  filter_upwards [eventually_ge_atTop (max 4 (4*max Rcoef (max Ecoef Mcoef)))] with z hz
  intro μ Rpacket Rmean Rcorr A E M Dq N hμ hμ₁ hPacket hMean hCorr support meanCost corrCost
    hA hE hM hN f b ν K
  have hz₄ : 4 ≤ z := (le_max_left _ _).trans hz
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 4).trans hz₄
  have y₁ : 1 ≤ z^2 := one_le_pow₀ hz₁
  have hlog : Real.log f = z^3 := log_second_packet_frequency_eq (zero_le_one.trans hz₁)
  have hp : 0 < f := Real.exp_pos _
  have hf : 1 ≤ f := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg z) _)
  let Y := Real.exp (((z^2)^(3/2:ℝ))/4)
  have hlogY : Real.log f = (z^2)^(3/2:ℝ) := Real.log_exp _
  have cost (L : ℝ) (hL : L ≤ max Rcoef (max Ecoef Mcoef)) : Real.exp (L*z^2) ≤ Y := by
    apply Real.exp_le_exp.mpr
    rw [← hlogY,hlog]
    have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4)).trans ((le_max_right _ _).trans hz))
      (sq_nonneg z)
    nlinarith only [h]
  have radiusCost : Real.exp (Rcoef*z^2) ≤ Y := cost _ (le_max_left _ _)
  have oscCost : E/f ≤ Y/f :=
    div_le_div_of_nonneg_right (hE.2.trans (cost _ ((le_max_left _ _).trans (le_max_right _ _)))) hp.le
  have tailCost : M/f^2 ≤ Y/f^2 :=
    div_le_div_of_nonneg_right (hM.2.trans (cost _ ((le_max_right _ _).trans (le_max_right _ _)))) (sq_nonneg _)
  have hSix : (6:ℝ) ≤ f^2 := by
    have hTwo : (2:ℝ) ≤ Real.log f := by
      rw [hlog]
      have hMono : z^1 ≤ z^3 := pow_le_pow_right₀ hz₁ (by decide)
      simpa only [pow_one] using ((by norm_num : (2:ℝ) ≤ 4).trans hz₄).trans (by simpa only [pow_one] using hMono)
    calc
      _ ≤ (1+Real.log f)^2 := by nlinarith only [hTwo]
      _ ≤ (Real.exp (Real.log f))^2 :=
        pow_le_pow_left₀ (by linarith only [hTwo]) (by simpa only [add_comm] using Real.add_one_le_exp (Real.log f)) _
      _ = _ := by rw [Real.exp_log hp]
  have correctionCost : 6*f^(-(N:ℝ)+Dq) ≤ Y/f^2 := calc
    _ ≤ 6*f^(-4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hN])) (by norm_num)
    _ = (6/f^2)/f^2 := by
      rw [Real.rpow_neg hp.le,Real.rpow_ofNat]
      field_simp
    _ ≤ 1/f^2 := div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hp)).mpr (by simpa using hSix)) (sq_nonneg _)
    _ ≤ Y/f^2 := div_le_div_of_nonneg_right (Real.one_le_exp (div_nonneg (Real.rpow_nonneg (sq_nonneg z) _) (by norm_num))) (sq_nonneg _)
  let d : Fin 3 → ℝ := ![A+E/f,M/f^2,6*f^(-(N:ℝ)+Dq)]
  let r : Fin 3 → ℝ := ![2*Rpacket,Rmean,Rcorr]
  let B := outerPacketRadialEnvelope (5/4) d r
  have hD (i : Fin 3) : 0 ≤ d i := by
    fin_cases i <;> dsimp only [d]
    · exact add_nonneg hA.1 (div_nonneg hE.1 hp.le)
    · exact div_nonneg hM.1 (sq_nonneg _)
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hp.le _)
  have hR (i : Fin 3) : 0 < r i := by
    fin_cases i <;> dsimp only [r]
    · exact mul_pos zero_lt_two hPacket
    · exact hMean
    · exact hCorr
  have comparison (p : ℝ) (h₁ : 1/4 ≤ p) (h₂ : p ≤ 1) :
      (∑ i, d i*(r i)^p) ≤ (C+3)*Real.exp (-(1/2:ℝ)*z^2) := by
    have main := outerPacketMoment_at_quarter_frequency y₁ hμ hμ₁ hC h₁ h₂
      (mul_nonneg zero_le_two hPacket.le) hMean.le hCorr.le
      support (meanCost.trans radiusCost) (corrCost.trans radiusCost)
    change (C*μ*Real.exp (z^2)+Y/f)*(2*Rpacket)^p+(Y/f^2)*Rmean^p+
      (Y/f^2)*Rcorr^p ≤ _ at main
    simp only [Fin.sum_univ_three,d,r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hA.2 oscCost)
      (Real.rpow_nonneg (mul_nonneg zero_le_two hPacket.le) _))
      (mul_le_mul_of_nonneg_right tailCost (Real.rpow_nonneg hMean.le _)))
      (mul_le_mul_of_nonneg_right correctionCost (Real.rpow_nonneg hCorr.le _))).trans main
  have ae : b =ᵐ[ν] B := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have cut : x ∈ Ico 0 (2*Rpacket) ↔ x ∈ Iio (2*Rpacket) := ⟨fun h => h.2,fun h => ⟨hx.le,h⟩⟩
    change (Iio (2*Rpacket)).indicator (fun _ => A+E/f) x+
        (M/f^2)*radialPowerEnvelope (5/4) Rmean x+(6*f^(-(N:ℝ)+Dq))*radialPowerEnvelope (5/4) Rcorr x =
        (A+E/f)*(Ico 0 (2*Rpacket)).indicator (fun _ => 1) x+
        (M/f^2)*radialPowerEnvelope (5/4) Rmean x+(6*f^(-(N:ℝ)+Dq))*radialPowerEnvelope (5/4) Rcorr x
    by_cases h : x ∈ Iio (2*Rpacket)
    · simp only [indicator_of_mem h,indicator_of_mem (cut.mpr h),mul_one]
    · simp only [indicator_of_notMem h,indicator_of_notMem (fun hx => h (cut.mp hx)),mul_zero,zero_add]
  have h₁ := eLpNorm_outerPacketRadialEnvelope (a := 5/4) (p := 1) le_rfl (by simp)
    (by norm_num) d r hD hR
  have h₄ := eLpNorm_outerPacketRadialEnvelope (a := 5/4) (p := 4) (by norm_num) (by norm_num)
    (by norm_num) d r hD hR
  simp only [ENNReal.toReal_one,ENNReal.toReal_ofNat,mul_one,div_one,Real.rpow_one] at h₁ h₄
  have hB₁ : eLpNorm B 1 ν ≤ ENNReal.ofReal K := by
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := comparison 1 (by norm_num) le_rfl
    simp only [Real.rpow_one] at h
    norm_num at ⊢
    calc
      _ ≤ 5*((C+3)*Real.exp (-(1/2:ℝ)*z^2)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = K := by unfold K; ring
  have hB₄ : eLpNorm B 4 ν ≤ ENNReal.ofReal K := by
    refine h₄.trans (ENNReal.ofReal_le_ofReal ?_)
    have cw : (1+(5/4*(4:ℝ)-1)⁻¹)^(1/4:ℝ) ≤ 5 := by
      norm_num
      exact (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 5/4) (by norm_num)).trans (by norm_num)
    have hsum : 0 ≤ ∑ i, d i*(r i)^(1/4:ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (Real.rpow_nonneg (hR i).le _)
    calc
      _ ≤ 5*((C+3)*Real.exp (-(1/2:ℝ)*z^2)) :=
        mul_le_mul cw (comparison (1/4) le_rfl (by norm_num)) hsum (by norm_num)
      _ = K := by unfold K; ring
  exact ⟨((outerPacketRadialEnvelope_moments (a := 5/4) (by norm_num) d r hD hR).1).congr ae.symm,
    (eLpNorm_congr_ae ae).le.trans hB₁,(eLpNorm_congr_ae ae).le.trans hB₄⟩

end ChaplyginBlowup.Seed
