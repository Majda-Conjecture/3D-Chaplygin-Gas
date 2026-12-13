import ChaplyginBlowup.EllipticEquation

/-! Identify the normalized coefficient with ρ(x)/ρ(0) and restore the physical density in the integral identities. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal

namespace ChaplyginBlowup.Helmholtz

def relativeDensity (ρ : Space → ℝ) (x : Space) : ℝ := ρ x / ρ 0 - 1

def densityCoefficient (ρ : Space → ℝ) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) : SmallCoefficient := by
  have hmeas : AEMeasurable (relativeDensity ρ) volume := (hρ.div_const _).sub_const _
  have hb' : ∀ᵐ x ∂volume, ‖relativeDensity ρ x‖ ≤ 1/2 := by simpa only [Real.norm_eq_abs] using hb
  let h := memLp_top_of_bound hmeas.aestronglyMeasurable _ hb'
  refine ⟨h.toLp _, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb')
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] using he

theorem densityCoefficient_ae (ρ : Space → ℝ) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) :
    ((densityCoefficient ρ hρ hb).val : Space → ℝ) =ᵐ[volume] relativeDensity ρ := by
  have hm : AEMeasurable (relativeDensity ρ) volume := (hρ.div_const _).sub_const _
  have h := memLp_top_of_bound hm.aestronglyMeasurable (1/2 : ℝ)
    (show ∀ᵐ x ∂volume, ‖relativeDensity ρ x‖ ≤ 1/2 by simpa only [Real.norm_eq_abs] using hb)
  exact h.coeFn_toLp

/-- A time estimate uniform in the spatial variable passes to the L∞ coefficient even though the spatial Lebesgue measure is infinite. -/
theorem densityCoefficient_path {ρ : ℝ → Space → ℝ} (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    (L : ℝ≥0) (hL : ∀ t s, ∀ᵐ x ∂volume,
      |relativeDensity (ρ t) x - relativeDensity (ρ s) x| ≤ L * dist t s) :
    LipschitzWith L (fun t => densityCoefficient (ρ t) (hρ t) (hb t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  let a := densityCoefficient (ρ t) (hρ t) (hb t)
  let b := densityCoefficient (ρ s) (hρ s) (hb s)
  change dist a.val b.val ≤ L * dist t s
  rw [dist_eq_norm]
  have he : ∀ᵐ x ∂volume, ‖(a.val-b.val) x‖ ≤ L * dist t s := by
    filter_upwards [Lp.coeFn_sub a.val b.val, densityCoefficient_ae (ρ t) (hρ t) (hb t),
      densityCoefficient_ae (ρ s) (hρ s) (hb s), hL t s] with x hx ht hs h
    change a.val x = _ at ht
    change b.val x = _ at hs
    simpa only [hx,Pi.sub_apply,ht,hs,Real.norm_eq_abs] using h
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound he)
  simpa only [Lp.norm_def, eLpNorm_exponent_top, ENNReal.toReal_ofReal (mul_nonneg L.coe_nonneg dist_nonneg)] using h

def SolvesMassEquation (ρ : Space → ℝ) (H : VelocityL2) (p : Potential × VelocityL2) : Prop :=
  p ∈ homogeneousSpace volume ∧
  ∀ φ : ScalarTest, (∫ x, ρ x * ⟪H x - p.2 x, gradient φ x⟫) = 0

private theorem mass_integrand_ae {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) (H G : VelocityL2) (φ : ScalarTest) :
    (fun x => ρ x * ⟪H x - G x, gradient φ x⟫) =ᵐ[volume]
      fun x => ρ 0 * ((1 + (densityCoefficient ρ hρ hb).val x) * ⟪H x - G x, gradient φ x⟫) := by
  filter_upwards [densityCoefficient_ae ρ hρ hb] with x hx
  rw [hx, relativeDensity]
  field_simp [h₀.ne']
  ring

theorem mass_test_integrable {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) (H G : VelocityL2) (φ : ScalarTest) :
    Integrable (fun x => ρ x * ⟪H x - G x, gradient φ x⟫) volume :=
  ((normalized_test_integrable (densityCoefficient ρ hρ hb) H G φ).const_mul (ρ 0)).congr
    (mass_integrand_ae h₀ hρ hb H G φ).symm

theorem solves_iff_physical {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) (H : VelocityL2) (p : Potential × VelocityL2) :
    SolvesPotential (densityCoefficient ρ hρ hb) H p ↔ SolvesMassEquation ρ H p := by
  let a := densityCoefficient ρ hρ hb
  have he (φ : ScalarTest) :
      (∫ x, ρ x * ⟪H x - p.2 x, gradient φ x⟫) =
        ρ 0 * ∫ x, (1 + a.val x) * ⟪H x - p.2 x, gradient φ x⟫ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (mass_integrand_ae h₀ hρ hb H p.2 φ)
  change (_ ∧ ∀ φ : ScalarTest, _) ↔ (_ ∧ ∀ φ : ScalarTest, _)
  apply and_congr_right
  intro _
  apply forall_congr'
  intro φ
  rw [he, mul_eq_zero]
  simp [h₀.ne', a]

/-- Existence and uniqueness in the homogeneous Sobolev space for the weak equation defining the mass potential with density ρ. -/
theorem existsUnique_mass_equation {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) (H : VelocityL2) :
    ∃! p : Potential × VelocityL2, SolvesMassEquation ρ H p :=
  (existsUnique_congr (fun p => solves_iff_physical h₀ hρ hb H p)).mp
    (unique_elliptic_solution (densityCoefficient ρ hρ hb) H)

end ChaplyginBlowup.Helmholtz
