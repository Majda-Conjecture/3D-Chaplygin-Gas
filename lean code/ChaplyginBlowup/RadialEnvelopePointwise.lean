import ChaplyginBlowup.RadialEnvelope
import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Monotonicity and integrability of the radial envelope give a pointwise bound on r B(r) for use in the spatial cutoff error. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem radial_envelope_pointwise {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0))
    (hpos : ∀ s ∈ Ioi (0:ℝ), 0 ≤ B s) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r*B r) ≤ eLpNorm B 1 (volume.restrict (Ioi 0)) := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ = ∫⁻ _ in Ioo (0:ℝ) r, ENNReal.ofReal (B r) := by
      rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul hr.le,mul_comm]
    _ ≤ ∫⁻ s in Ioo (0:ℝ) r, ‖B s‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := r))] with s hs
      rw [Real.enorm_of_nonneg (hpos s hs.1)]
      exact ENNReal.ofReal_le_ofReal (hm hs.1 hr hs.2.le)
    _ ≤ _ := lintegral_mono_set (fun _ hs => hs.1)

/-- Scaled derivatives of the velocity and inverse sound speed are bounded by
the original envelope norm. There is no dependence on the envelope value at zero. -/
theorem radial_coefficient_derivatives {B : ℝ → ℝ} {b cMin : ℝ} (hcMin : 0 < cMin) (hb : 0 ≤ b)
    (hm : AntitoneOn B (Ioi 0)) (hpos : ∀ s ∈ Ioi (0:ℝ), 0 ≤ B s)
    (hn : eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal b)
    {x : Space} {c : Space → ℝ} {v : Space → Space} (hc : DifferentiableAt ℝ c x) (hl : cMin ≤ c x)
    (hcB : ‖fderiv ℝ c x‖ ≤ B ‖x‖) (hvB : ‖fderiv ℝ v x‖ ≤ B ‖x‖) :
    ‖x‖ * ‖fderiv ℝ v x‖ ≤ b ∧ ‖x‖ * ‖fderiv ℝ (fun y => (c y)⁻¹) x‖ ≤ (cMin^2)⁻¹*b := by
  by_cases hx : x = 0
  · simp [hx,hb,mul_nonneg (inv_nonneg.mpr (sq_nonneg cMin)) hb]
  have hr := norm_pos_iff.mpr hx
  have hB : ‖x‖ * B ‖x‖ ≤ b :=
    (ENNReal.ofReal_le_ofReal_iff hb).mp ((radial_envelope_pointwise hm hpos hr).trans hn)
  have hc0 := hcMin.trans_le hl
  have he : fderiv ℝ (fun y => (c y)⁻¹) x = -((c x)^2)⁻¹ • fderiv ℝ c x :=
    ((hasDerivAt_inv hc0.ne').comp_hasFDerivAt x hc.hasFDerivAt).fderiv
  refine ⟨(mul_le_mul_of_nonneg_left hvB hr.le).trans hB,?_⟩
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),mul_left_comm]
  exact mul_le_mul ((inv_le_inv₀ (sq_pos_of_pos hc0) (sq_pos_of_pos hcMin)).2 (pow_le_pow_left₀ hcMin.le hl 2))
    ((mul_le_mul_of_nonneg_left hcB hr.le).trans hB) (by positivity) (by positivity)

end ChaplyginBlowup.Acoustic
