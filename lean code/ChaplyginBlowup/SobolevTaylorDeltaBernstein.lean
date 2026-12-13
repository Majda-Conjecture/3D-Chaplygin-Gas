import ChaplyginBlowup.SchwartzSpectralDerivativeBound
import ChaplyginBlowup.SobolevTaylorBandOverlap

/-! Apply the directional Plancherel bound to the actual dyadic increments
and to the fixed, lowest Taylor low-pass. -/

noncomputable section

open LineDeriv
open scoped FourierTransform SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

theorem norm_iteratedLineDeriv_taylorDelta_toLp_le {n : ℕ} (j : ℕ) (f : 𝓢(Space,ℂ))
    (d : Fin n → Space) (hd : ∀ k, ‖d k‖ ≤ 1) :
    ‖(∂^{d} (taylorDelta j f)).toLp 2‖ ≤ (8*Real.pi*(2:ℝ)^j)^n*‖(taylorDelta j f).toLp 2‖ := by
  have support (ξ : Space) (hx : (2:ℝ)^(j+2) < ‖ξ‖) : (𝓕 (taylorDelta j f)) ξ = 0 := by
    rw [fourier_taylorDelta]
    have hZero : taylorDeltaSymbol j ξ = 0 := by
      by_contra h
      exact (not_lt_of_ge hx.le) (taylorDeltaSymbol_annulus h).2
    rw [hZero,zero_mul]
  simpa only [show 2*Real.pi*(2:ℝ)^(j+2) = 8*Real.pi*(2:ℝ)^j by rw [pow_add]; ring] using
    norm_iteratedLineDeriv_toLp_le_of_fourier_support (by positivity) (taylorDelta j f) d hd support

theorem norm_iteratedLineDeriv_taylorLowPass_zero_toLp_le {n : ℕ} (f : 𝓢(Space,ℂ))
    (d : Fin n → Space) (hd : ∀ k, ‖d k‖ ≤ 1) :
    ‖(∂^{d} (taylorLowPass 0 f)).toLp 2‖ ≤ (4*Real.pi)^n*‖(taylorLowPass 0 f).toLp 2‖ := by
  have support (ξ : Space) (hx : (2:ℝ) < ‖ξ‖) : (𝓕 (taylorLowPass 0 f)) ξ = 0 := by
    rw [fourier_taylorLowPass,pow_zero,inv_one,one_smul,taylorCutoff_zero hx.le,zero_mul]
  simpa only [show 2*Real.pi*2 = 4*Real.pi by ring] using
    norm_iteratedLineDeriv_toLp_le_of_fourier_support (by norm_num : (0:ℝ) ≤ 2) (taylorLowPass 0 f) d hd support

end ChaplyginBlowup.Sobolev
