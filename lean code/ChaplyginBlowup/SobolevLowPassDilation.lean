import ChaplyginBlowup.Equation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The normalized dilation of Taylor's fixed low-pass kernel.
Its Fourier symbol is rescaled and its L¹ norm does not grow. -/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped FourierTransform RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

def dilateLowPassKernel {E : Type*} [SMul ℝ E] (K : Space → E) (r : ℝ) (x : Space) : E :=
  r^3 • K (r • x)

theorem integrable_dilateLowPassKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Space → E} (hK : Integrable K) {r : ℝ} (hr : r ≠ 0) :
    Integrable (dilateLowPassKernel K r) :=
  Integrable.smul (r^3) (hK.comp_smul hr)

theorem integral_norm_dilateLowPassKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Space → E) {r : ℝ} (hr : 0 < r) :
    (∫ x, ‖dilateLowPassKernel K r x‖) = ∫ x, ‖K x‖ := by
  simp only [dilateLowPassKernel,norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _),integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖K x‖) r (hR := hr.le)]
  simp [Space,smul_eq_mul,pow_ne_zero 3 hr.ne']

/-- Change variables in the physical Fourier integral at the same dilation. -/
theorem fourier_dilateLowPassKernel (K : Space → ℂ) {r : ℝ} (hr : 0 < r) (ξ : Space) :
    (𝓕 (dilateLowPassKernel K r)) ξ = (𝓕 K) (r⁻¹ • ξ) := by
  let G (y : Space) := Real.fourierChar (-⟪y,r⁻¹ • ξ⟫_ℝ) • K y
  have hPhase (x : Space) : ⟪r • x,r⁻¹ • ξ⟫_ℝ = ⟪x,ξ⟫_ℝ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  rw [Real.fourier_eq,Real.fourier_eq]
  calc
    _ = ∫ x, r^3 • G (r • x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [G,dilateLowPassKernel,hPhase]
      exact smul_comm _ _ _
    _ = r^3 • (∫ x, G (r • x)) := integral_smul _ _
    _ = _ := by
      have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
      rw [Measure.integral_comp_smul_of_nonneg volume G r (hR := hr.le),hdim,
        smul_smul,mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'),one_smul]

end ChaplyginBlowup.Sobolev
