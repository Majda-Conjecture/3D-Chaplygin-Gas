import ChaplyginBlowup.SobolevTaylorLowPass
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Derivatives of a Taylor low-pass fall on its rescaled physical
kernel. Each spatial derivative costs exactly one factor of the scale. -/

noncomputable section

open MeasureTheory ContinuousLinearMap InnerProductSpace LineDeriv
open scoped FourierTransform SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

private theorem lineDeriv_convolution_left (d : Space) (K f : 𝓢(Space,ℂ)) :
    ∂_{d} (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K f) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (∂_{d} K) f := by
  apply (FourierTransform.fourierCLE ℂ 𝓢(Space,ℂ)).injective
  change 𝓕 (∂_{d} (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K f)) =
    𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (∂_{d} K) f)
  rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_convolution,
    SchwartzMap.fourier_convolution, SchwartzMap.fourier_lineDerivOp_eq]
  apply SchwartzMap.ext
  intro ξ
  have hTemperate : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  simp only [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply hTemperate,
    SchwartzMap.pairing_apply_apply,ContinuousLinearMap.mul_apply',Complex.real_smul,smul_eq_mul]
  ring

private theorem iteratedLineDeriv_convolution_left {n : ℕ} (d : Fin n → Space) (K f : 𝓢(Space,ℂ)) :
    ∂^{d} (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K f) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (∂^{d} K) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, ih (Fin.tail d), lineDeriv_convolution_left,
      ← iteratedLineDerivOp_succ_left]

private theorem iteratedLineDeriv_dilatedSchwartz {n : ℕ} (dirs : Fin n → Space)
    {r : ℝ} (hr : 0 < r) (K : 𝓢(Space,ℂ)) :
    let D : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
    ∂^{dirs} (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ D K) =
      r^n • (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ D (∂^{dirs} K)) := by
  intro D
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, ih (Fin.tail dirs), lineDerivOp_smul,
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
    have hD : D (dirs 0) = r • dirs 0 := rfl
    rw [hD,lineDerivOp_left_smul,map_smul,smul_smul,pow_succ,iteratedLineDerivOp_succ_left]

theorem norm_lineDeriv_taylorLowPass_le {n : ℕ} (dirs : Fin n → Space)
    {B : ℝ} (j : ℕ) (f : 𝓢(Space,ℂ)) (hf : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    ‖(∂^{dirs} (taylorLowPass j f)) x‖ ≤
      ((2:ℝ)^j)^n*(∫ y : Space, ‖(∂^{dirs} taylorKernel) y‖)*B := by
  let r : ℝ := 2^j
  have hr : 0 < r := by dsimp only [r]; positivity
  let K := ∂^{dirs} taylorKernel
  let G := ∂^{dirs} (taylorKernelAtScale r hr)
  have eq (y : Space) : G y = (r^n:ℝ) • dilateLowPassKernel K r y := by
    dsimp only [G,taylorKernelAtScale]
    rw [iteratedLineDerivOp_smul,iteratedLineDeriv_dilatedSchwartz dirs hr,smul_comm]
    rfl
  have hInt : Integrable (fun y : Space => ‖G y‖*B) := G.integrable.norm.mul_const B
  rw [taylorLowPass,iteratedLineDeriv_convolution_left,SchwartzMap.convolution_apply]
  change ‖∫ y : Space, G y*f (x-y)‖ ≤ _
  refine (norm_integral_le_of_norm_le hInt (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · have hG : (∫ y : Space, ‖G y‖) = r^n*(∫ y : Space, ‖K y‖) := calc
      _ = ∫ y : Space, r^n*‖dilateLowPassKernel K r y‖ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [eq,norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
      _ = _ := by rw [integral_const_mul,integral_norm_dilateLowPassKernel K hr]
    rw [integral_mul_const,hG]

end ChaplyginBlowup.Sobolev
