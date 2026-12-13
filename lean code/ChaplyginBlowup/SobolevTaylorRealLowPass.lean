import ChaplyginBlowup.SobolevTaylorLowPass

/-! The even, real cutoff gives a real convolution kernel, so the Taylor
argument applies to the physical real-valued fields. -/

noncomputable section

open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate InnerProductSpace

namespace ChaplyginBlowup.Sobolev

private theorem conj_taylorCutoff (ξ : Space) : conj (taylorCutoff ξ) = taylorCutoff ξ := by
  change conj ((_ : ℝ) : ℂ) = ((_ : ℝ) : ℂ)
  exact Complex.conj_ofReal _

theorem conj_taylorKernel (x : Space) : conj (taylorKernel x) = taylorKernel x := by
  have even : (fun ξ => taylorCutoff (-ξ)) = (taylorCutoff : Space → ℂ) :=
    funext taylorCutoff_even
  change conj ((𝓕⁻ taylorCutoff) x) = (𝓕⁻ taylorCutoff) x
  rw [SchwartzMap.fourierInv_coe]
  calc
    conj ((𝓕⁻ (taylorCutoff : Space → ℂ)) x) = (𝓕 (taylorCutoff : Space → ℂ)) x := by
      rw [fourierInv_eq',fourier_eq',← integral_conj]
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [smul_eq_mul, map_mul, conj_taylorCutoff, ← Complex.exp_conj,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, Complex.ofReal_neg]
    _ = (𝓕⁻ (taylorCutoff : Space → ℂ)) x := by
      rw [fourierInv_eq_fourier_comp_neg, even]

theorem conj_taylorKernelAtScale (r : ℝ) (hr : 0 < r) (x : Space) :
    conj (taylorKernelAtScale r hr x) = taylorKernelAtScale r hr x := by
  rw [taylorKernelAtScale_apply, dilateLowPassKernel, Complex.real_smul, map_mul,
    Complex.conj_ofReal, conj_taylorKernel]

def taylorLowPassℝ (j : ℕ) (f : 𝓢(Space,ℝ)) : 𝓢(Space,ℝ) :=
  (taylorLowPass j (f.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM

theorem ofReal_taylorLowPassℝ (j : ℕ) (f : 𝓢(Space,ℝ)) (x : Space) :
    (taylorLowPassℝ j f x : ℂ) = taylorLowPass j (f.postcompCLM Complex.ofRealCLM) x := by
  rw [taylorLowPassℝ,SchwartzMap.postcompCLM_apply]
  apply Complex.conj_eq_iff_re.mp
  rw [taylorLowPass,SchwartzMap.convolution_apply]
  change conj (∫ y : Space, taylorKernelAtScale (2^j) (by positivity) y * (f (x-y) : ℂ)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul, conj_taylorKernelAtScale, Complex.conj_ofReal]
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.mul_apply']

theorem norm_taylorLowPassℝ_le {B : ℝ} (j : ℕ) (f : 𝓢(Space,ℝ))
    (hf : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    ‖taylorLowPassℝ j f x‖ ≤ (∫ y : Space, ‖taylorKernel y‖)*B := by
  rw [← Complex.norm_real,ofReal_taylorLowPassℝ]
  exact norm_taylorLowPass_le j _ (fun y => by
    rw [SchwartzMap.postcompCLM_apply]
    simpa only [Complex.ofRealCLM_apply,Complex.norm_real] using hf y) x

end ChaplyginBlowup.Sobolev
