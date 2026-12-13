import ChaplyginBlowup.SobolevLowPassDilation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution

/-! A fixed smooth low-pass of the kind used in Taylor's Sobolev composition
proof. The Fourier multiplier and the physical convolution are the same
operator on Schwartz functions. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap Convolution
open scoped FourierTransform SchwartzMap

namespace ChaplyginBlowup.Sobolev

private def taylorBump : ContDiffBump (0 : Space) :=
  ⟨1,2,zero_lt_one,one_lt_two⟩

def taylorCutoff : 𝓢(Space,ℂ) :=
  (taylorBump.hasCompactSupport.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp taylorBump.contDiff)

theorem taylorCutoff_one {ξ : Space} (h : ‖ξ‖ ≤ 1) : taylorCutoff ξ = 1 := by
  change (taylorBump ξ : ℂ) = 1
  rw [taylorBump.one_of_mem_closedBall (by simpa [taylorBump,Metric.mem_closedBall,dist_zero_right] using h)]
  norm_cast

theorem taylorCutoff_zero {ξ : Space} (h : 2 ≤ ‖ξ‖) : taylorCutoff ξ = 0 := by
  change (taylorBump ξ : ℂ) = 0
  rw [taylorBump.zero_of_le_dist (by simpa [taylorBump,dist_zero_right] using h)]
  norm_cast

theorem norm_taylorCutoff_le_one (ξ : Space) : ‖taylorCutoff ξ‖ ≤ 1 := by
  change ‖(taylorBump ξ : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_of_nonneg taylorBump.nonneg]
  exact taylorBump.le_one

theorem norm_taylorCutoff_sub_le_one (ξ η : Space) : ‖taylorCutoff ξ-taylorCutoff η‖ ≤ 1 := by
  change ‖(taylorBump ξ : ℂ)-(taylorBump η : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [taylorBump.nonneg' ξ,taylorBump.le_one (x := η)],
    by linarith only [taylorBump.nonneg' η,taylorBump.le_one (x := ξ)]⟩

theorem taylorCutoff_even (ξ : Space) : taylorCutoff (-ξ) = taylorCutoff ξ := by
  change (taylorBump (-ξ) : ℂ) = (taylorBump ξ : ℂ)
  rw [taylorBump.neg]

def taylorKernel : 𝓢(Space,ℂ) := 𝓕⁻ taylorCutoff

def taylorKernelAtScale (r : ℝ) (hr : 0 < r) : 𝓢(Space,ℂ) :=
  let d : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  r^3 • (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ d taylorKernel)

theorem taylorKernelAtScale_apply (r : ℝ) (hr : 0 < r) (x : Space) :
    taylorKernelAtScale r hr x = dilateLowPassKernel taylorKernel r x := rfl

theorem fourier_taylorKernelAtScale (r : ℝ) (hr : 0 < r) (ξ : Space) :
    (𝓕 (taylorKernelAtScale r hr)) ξ = taylorCutoff (r⁻¹ • ξ) := by
  have hCoe : (taylorKernelAtScale r hr : Space → ℂ) = dilateLowPassKernel taylorKernel r :=
    funext (taylorKernelAtScale_apply r hr)
  rw [SchwartzMap.fourier_coe,hCoe,fourier_dilateLowPassKernel _ hr,
    ← SchwartzMap.fourier_coe,taylorKernel,FourierTransform.fourier_fourierInv_eq]

/-- The low-pass at scale (2^j), acting as the same convolution in physical space. -/
def taylorLowPass (j : ℕ) (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (taylorKernelAtScale (2^j) (by positivity)) f

theorem fourier_taylorLowPass (j : ℕ) (f : 𝓢(Space,ℂ)) (ξ : Space) :
    (𝓕 (taylorLowPass j f)) ξ = taylorCutoff (((2:ℝ)^j)⁻¹ • ξ)*(𝓕 f) ξ := by
  rw [taylorLowPass,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,
    fourier_taylorKernelAtScale]
  rfl

/-- The uniform pointwise bound on the low-pass uses the L¹ norm of the one
fixed kernel. The change of frequency scale leaves this coefficient unchanged. -/
theorem norm_taylorLowPass_le {B : ℝ} (j : ℕ) (f : 𝓢(Space,ℂ)) (hf : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    ‖taylorLowPass j f x‖ ≤ (∫ y : Space, ‖taylorKernel y‖)*B := by
  let r : ℝ := 2^j
  have hr : 0 < r := by dsimp only [r]; positivity
  let K := taylorKernelAtScale r hr
  have hInt : Integrable (fun y : Space => ‖K y‖*B) := K.integrable.norm.mul_const B
  rw [taylorLowPass,SchwartzMap.convolution_apply]
  change ‖∫ y : Space, K y*f (x-y)‖ ≤ _
  refine (norm_integral_le_of_norm_le hInt (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · rw [integral_mul_const]
    exact congrArg (fun u : ℝ => u*B) (by
      simpa only [K,taylorKernelAtScale_apply] using integral_norm_dilateLowPassKernel taylorKernel hr)

end ChaplyginBlowup.Sobolev
