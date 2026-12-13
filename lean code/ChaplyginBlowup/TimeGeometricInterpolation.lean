import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Time Hölder keeps the first power of the high norm after
absorption. The argument uses the same product of real powers as
OpenAI's WeightedInterpolation.lean. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem memLp_nonneg_rpow_inv {f : α → ℝ} (hf : Integrable f μ)
    (hf₀ : 0 ≤ᵐ[μ] f) {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => f x^a) (ENNReal.ofReal a⁻¹) μ := by
  let p := ENNReal.ofReal a⁻¹
  have he : p*ENNReal.ofReal a = 1 := by
    dsimp only [p]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]
  have hN : MemLp (fun x => ‖f x‖^a) p μ := by
    refine ⟨(hf.aestronglyMeasurable.norm.aemeasurable.pow_const a).aestronglyMeasurable,?_⟩
    rw [eLpNorm_norm_rpow _ ha,he]
    exact ENNReal.rpow_lt_top_of_nonneg ha.le (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top
  apply hN.ae_eq
  filter_upwards [hf₀] with x hx
  rw [Real.norm_of_nonneg hx]

/-- Time integral of a geometric mean with the exact endpoint powers. -/
theorem integral_geometricMean_le {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∫ x, f x^a*g x^(1-a) ∂μ) ≤ (∫ x, f x ∂μ)^a*(∫ x, g x ∂μ)^(1-a) := by
  rcases eq_or_lt_of_le ha with rfl | h₀
  · simp
  rcases eq_or_lt_of_le ha₁ with rfl | h₁
  · simp
  have hb : 0 < 1-a := sub_pos.mpr h₁
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.inv_one_sub_inv h₀ h₁)
    (hf₀.mono fun _ hx => Real.rpow_nonneg hx a) (hg₀.mono fun _ hx => Real.rpow_nonneg hx (1-a))
    (memLp_nonneg_rpow_inv hf hf₀ h₀) (memLp_nonneg_rpow_inv hg hg₀ hb)
  have hF : (∫ x, (f x^a)^a⁻¹ ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf₀] with x hx
    rw [← Real.rpow_mul hx,mul_inv_cancel₀ h₀.ne',Real.rpow_one]
  have hG : (∫ x, (g x^(1-a))^(1-a)⁻¹ ∂μ) = ∫ x, g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg₀] with x hx
    rw [← Real.rpow_mul hx,mul_inv_cancel₀ hb.ne',Real.rpow_one]
  simpa only [hF,hG,one_div,inv_inv] using h

theorem integrable_geometricMean {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Integrable (fun x => f x^a*g x^(1-a)) μ := by
  have hMeas : AEStronglyMeasurable (fun x => f x^a*g x^(1-a)) μ :=
    (hf.aestronglyMeasurable.aemeasurable.pow_const a).aestronglyMeasurable.mul
      ((hg.aestronglyMeasurable.aemeasurable.pow_const (1-a)).aestronglyMeasurable)
  apply (hf.add hg).mono' hMeas
  filter_upwards [hf₀,hg₀] with x h₁ h₂
  have h₀ : 0 ≤ f x+g x := add_nonneg h₁ h₂
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  change ‖f x^a*g x^(1-a)‖ ≤ f x+g x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h₁ _) (Real.rpow_nonneg h₂ _))]
  calc
    _ ≤ (f x+g x)^a*(f x+g x)^(1-a) := mul_le_mul
      (Real.rpow_le_rpow h₁ (le_add_of_nonneg_right h₂) ha)
      (Real.rpow_le_rpow h₂ (le_add_of_nonneg_left h₁) hb)
      (Real.rpow_nonneg h₂ _) (Real.rpow_nonneg h₀ _)
    _ = _ := by rw [← Real.rpow_add_of_nonneg h₀ ha hb,show a+(1-a) = 1 by ring,Real.rpow_one]

theorem integral_le_of_geometricMean_bound {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g)
    {a C : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (hBound : h ≤ᵐ[μ] fun x => C*(f x^a*g x^(1-a))) :
    (∫ x, h x ∂μ) ≤ C*((∫ x, f x ∂μ)^a*(∫ x, g x ∂μ)^(1-a)) := by
  have hG := integrable_geometricMean hf hg hf₀ hg₀ ha ha₁
  refine (integral_mono_ae hh (hG.const_mul C) hBound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_geometricMean_le hf hg hf₀ hg₀ ha ha₁) hC

end ChaplyginBlowup
