import ChaplyginBlowup.AngleProfile
import ChaplyginBlowup.OuterCentralShear
import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame

/-! Read the central shear directly from the leading physical harmonic
at the target time, including its frequency and amplitude normalization. -/
noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open EulerPacketNormalizedPrimary

set_option backward.isDefEq.respectTransparency false in
theorem centered_packet_target_gradient {μ ν freq A : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (hf : freq ≠ 0) (φ : Space → ℝ) (amp : Space → Space) (m u : Space)
    (hφ : DifferentiableAt ℝ φ 0) (ha : DifferentiableAt ℝ amp 0)
    (hZero : φ 0 = 0) (hm : gradient φ 0 = m)
    (hAmp : amp 0 = (μ*(ν*A/(‖m‖*‖u‖))) • u) :
    let pulse (x : Space) := (freq⁻¹*Angle.profile ν (freq*φ x)) • amp x
    fderiv ℝ pulse 0 = (μ*A) • (innerSL ℝ (unit m)).smulRight (unit u) := by
  intro pulse
  have hDφ : fderiv ℝ φ 0 = innerSL ℝ m := by
    apply ContinuousLinearMap.ext
    intro e
    rw [innerSL_apply_apply, ← inner_gradient_left, hm]
  have hScaled : HasFDerivAt (fun x => freq*φ x) (freq • innerSL ℝ m) 0 := by
    rw [← hDφ]
    exact hφ.hasFDerivAt.const_smul freq
  have hSlope : HasDerivAt (Angle.profile ν) ν⁻¹ 0 := by
    have h := Angle.profile_hasDerivAt hν hν₁ 0
    have he := h.deriv.symm.trans (Angle.profile_slope_zero hν hν₁)
    simpa only [he] using h
  have hWave := (hSlope.comp_hasFDerivAt_of_eq (0:Space) hScaled (by rw [hZero,mul_zero])).const_smul freq⁻¹
  let f (x : Space) := freq⁻¹*Angle.profile ν (freq*φ x)
  have hf₀ : f 0 = 0 := by simp only [f,hZero,mul_zero,Angle.profile_at_zero]
  have hWave' : HasFDerivAt f (freq⁻¹ • (ν⁻¹ • (freq • innerSL ℝ m))) 0 := hWave
  have hpulse : fderiv ℝ pulse 0 = f 0 • fderiv ℝ amp 0 +
      (freq⁻¹ • (ν⁻¹ • (freq • innerSL ℝ m))).smulRight (amp 0) :=
    (hWave'.smul ha.hasFDerivAt).fderiv
  rw [hpulse,hf₀,hAmp]
  apply ContinuousLinearMap.ext
  intro e
  simp only [unit,ContinuousLinearMap.add_apply,smulRight_apply,smul_apply,zero_smul,zero_add,innerSL_apply_apply,
    real_inner_smul_left,smul_eq_mul,smul_smul,div_eq_mul_inv,mul_inv_rev]
  congr 1
  field_simp [hν.ne',hf] <;> ring

theorem outer_slow_center_error {μ freq C Cq G shift : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hf : 1 ≤ freq) (hC : 0 ≤ C)
    (hPay : Cq*G ≤ shift*Real.log freq) (hGap : 1 ≤ (N:ℝ)-shift)
    (hCost : Real.log ((C+3)/μ) ≤ (3/4)*Real.log freq) :
    μ⁻¹*(C*freq⁻¹+3*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ≤ freq^(-(1/4):ℝ) := by
  have hf₀ := zero_lt_one.trans_le hf
  have hLoss : (C+3)/μ ≤ freq^(3/4:ℝ) := by
    rw [Real.rpow_def_of_pos hf₀,← Real.exp_log (div_pos (by linarith only [hC]) hμ)]
    exact Real.exp_le_exp.mpr (by linarith only [hCost])
  have hCorr : Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ freq⁻¹ := calc
    _ ≤ Real.exp (-Real.log freq) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hGap (Real.log_nonneg hf)
      linarith only [hPay,h]
    _ = _ := by rw [Real.exp_neg,Real.exp_log hf₀]
  calc
    _ ≤ μ⁻¹*(C*freq⁻¹+3*freq⁻¹) := by gcongr
    _ = ((C+3)/μ)*freq⁻¹ := by ring
    _ ≤ freq^(3/4:ℝ)*freq⁻¹ := mul_le_mul_of_nonneg_right hLoss (inv_nonneg.mpr hf₀.le)
    _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hf₀]; norm_num

end ChaplyginBlowup.Acoustic
