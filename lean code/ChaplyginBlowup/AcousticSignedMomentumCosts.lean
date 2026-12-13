import ChaplyginBlowup.AcousticMomentumCosts

/-! The endpoint bound following from the original signed radial identity.
The bulk and sphere integrals retain their separate nonnegative costs. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

/-- The signed integrated radial momentum controls the sum of the actual
positive bulk and sphere contributions by endpoint momenta and the two
physical absolute work terms. -/
theorem signedMomentum_positive_costs {τ : Measure ℝ} {M₀ M₁ : ℝ}
    {V B S : ℝ → ℝ} (hV : Integrable V τ) (hB : Integrable B τ) (hS : Integrable S τ)
    (hB₀ : 0 ≤ᵐ[τ] B) (hS₀ : 0 ≤ᵐ[τ] S) (hVint : (∫ t, V t ∂τ) = M₁-M₀)
    {r W : SpaceTime → ℝ}
    (hSplit : (fun t => V t+B t+S t) =ᵐ[τ] fun t => ∫ x, r (t,x)+W (t,x)) :
    (∫⁻ t, ENNReal.ofReal (B t) ∂τ)+(∫⁻ t, ENNReal.ofReal (S t) ∂τ) ≤
      ‖M₀‖ₑ+‖M₁‖ₑ+∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖W (t,x)‖ₑ) ∂volume ∂τ := by
  have he := integral_congr_ae hSplit
  change (∫ t, (V+B) t+S t ∂τ) = _ at he
  rw [integral_add (hV.add hB) hS] at he
  change (∫ t, V t+B t ∂τ)+(∫ t, S t ∂τ) = _ at he
  rw [integral_add hV hB,hVint] at he
  let e := ∫ t, ∫ x, r (t,x)+W (t,x) ∂volume ∂τ
  have hb : 0 ≤ ∫ t, B t ∂τ := integral_nonneg_of_ae hB₀
  have hs : 0 ≤ ∫ t, S t ∂τ := integral_nonneg_of_ae hS₀
  have h : (∫ t, B t ∂τ)+(∫ t, S t ∂τ) ≤ |M₀|+|M₁|+|e| := by
    change M₁-M₀+(∫ t, B t ∂τ)+(∫ t, S t ∂τ) = e at he
    linarith only [he,le_abs_self M₀,neg_le_abs M₁,le_abs_self e]
  rw [← ofReal_integral_eq_lintegral_ofReal hB hB₀,← ofReal_integral_eq_lintegral_ofReal hS hS₀,
    ← ENNReal.ofReal_add hb hs]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h'
  simp only [← Real.norm_eq_abs,ofReal_norm] at h'
  apply h'.trans
  apply add_le_add_right
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t =>
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => enorm_add_le _ _))

end ChaplyginBlowup.Acoustic
