import ChaplyginBlowup.AnnularMassGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The radial bound on the sound speed gives the smallness condition on the density used in the mass projection. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Helmholtz

/-- Integration along the line from the origin in the direction of `x`. -/
theorem sound_oscillation_le_radial_integral {c : Space → ℝ} {B : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) (hB : IntegrableOn B (Ioi 0)) (hB₀ : ∀ s, 0 ≤ B s)
    (hcB : ∀ x, ‖fderiv ℝ c x‖ ≤ B ‖x‖) (x : Space) :
    |c x - c 0| ≤ ∫ s in Ioi (0:ℝ), B s := by
  have hInt : 0 ≤ ∫ s in Ioi (0:ℝ), B s := integral_nonneg hB₀
  by_cases hx : x = 0
  · simpa only [hx,sub_self,abs_zero] using hInt
  let r := ‖x‖
  let e : Space := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have he : ‖e‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact inv_mul_cancel₀ hr.ne'
  have hre : r • e = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let f (s : ℝ) := c (s • e)
  let D (s : ℝ) := fderiv ℝ c (s • e) e
  have hder (s : ℝ) : HasDerivAt f (D s) s := by
    have hs : HasDerivAt (fun a : ℝ => a • e) e s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const e
    exact ((hc.differentiable one_ne_zero (s • e)).hasFDerivAt).comp_hasDerivAt s hs
  have hcont : Continuous D :=
    ((hc.continuous_fderiv (by norm_num)).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hFTC : (∫ s in (0:ℝ)..r, D s) = c x - c 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hcont.intervalIntegrable _ _)]
    change c (r • e)-c ((0:ℝ) • e) = _
    rw [hre,zero_smul]
  have hsub : Ioc (0:ℝ) r ⊆ Ioi 0 := fun _ hs => hs.1
  have hD (s : ℝ) (hs : s ∈ Ioc (0:ℝ) r) : |D s| ≤ B s := by
    have hnorm : ‖s • e‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs.1.le,he,mul_one]
    calc
      |D s| ≤ ‖fderiv ℝ c (s • e)‖ * ‖e‖ := (fderiv ℝ c (s • e)).le_opNorm e
      _ ≤ B s := by rw [he,mul_one]; simpa only [hnorm] using hcB (s • e)
  calc
    _ = |∫ s in (0:ℝ)..r, D s| := congrArg abs hFTC.symm
    _ ≤ ∫ s in (0:ℝ)..r, |D s| := intervalIntegral.abs_integral_le_integral_abs hr.le
    _ = ∫ s in Ioc (0:ℝ) r, |D s| := intervalIntegral.integral_of_le hr.le
    _ ≤ ∫ s in Ioc (0:ℝ) r, B s := by
      apply integral_mono_ae
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp (hcont.abs.intervalIntegrable _ _)
      · exact hB.mono_set hsub
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := r))]
          with s hs using hD s hs
    _ ≤ ∫ s in Ioi (0:ℝ), B s :=
      setIntegral_mono_set hB (Eventually.of_forall hB₀) (Eventually.of_forall hsub)

theorem relativeDensity_inv_sound_bound {c : Space → ℝ} {B : ℝ → ℝ} {cMin : ℝ}
    (hm : 0 < cMin) (hcMin : ∀ x, cMin ≤ c x) (hc : ContDiff ℝ 1 c)
    (hB : IntegrableOn B (Ioi 0)) (hB₀ : ∀ s, 0 ≤ B s)
    (hcB : ∀ x, ‖fderiv ℝ c x‖ ≤ B ‖x‖) (x : Space) :
    |relativeDensity (fun y => (c y)⁻¹) x| ≤ (∫ s in Ioi (0:ℝ), B s) / cMin := by
  have hx := hm.trans_le (hcMin x)
  have he : relativeDensity (fun y => (c y)⁻¹) x = (c 0 - c x)/c x := by
    change (c x)⁻¹/(c 0)⁻¹-1 = _
    rw [div_inv_eq_mul, sub_div,div_self hx.ne',div_eq_mul_inv,mul_comm]
  rw [he,abs_div,abs_of_pos hx,abs_sub_comm]
  exact (div_le_div_of_nonneg_right (sound_oscillation_le_radial_integral hc hB hB₀ hcB x) hx.le).trans
    (div_le_div_of_nonneg_left (integral_nonneg hB₀) hm (hcMin x))

theorem annular_density_of_sound_envelope {c : Space → ℝ} {B : ℝ → ℝ} {cMin : ℝ}
    (hm : 0 < cMin) (hcMin : ∀ x, cMin ≤ c x) (hc : ContDiff ℝ 1 c)
    (hB : IntegrableOn B (Ioi 0)) (hB₀ : ∀ s, 0 ≤ B s)
    (hcB : ∀ x, ‖fderiv ℝ c x‖ ≤ B ‖x‖)
    (hsmall : (∫ s in Ioi (0:ℝ), B s) ≤ cMin * annularDensityThreshold) :
    ∀ x, |relativeDensity (fun y => (c y)⁻¹) x| ≤ annularDensityThreshold := by
  intro x
  apply (relativeDensity_inv_sound_bound hm hcMin hc hB hB₀ hcB x).trans
  exact (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hsmall)

theorem annular_density_of_sound_radial_L1 {c : Space → ℝ} {B : ℝ → ℝ} {cMin : ℝ}
    (hm : 0 < cMin) (hcMin : ∀ x, cMin ≤ c x) (hc : ContDiff ℝ 1 c)
    (mB : Measurable B) (hB₀ : ∀ s, 0 ≤ B s)
    (hcB : ∀ x, ‖fderiv ℝ c x‖ ≤ B ‖x‖)
    (hsmall : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal (cMin * annularDensityThreshold)) :
    ∀ x, |relativeDensity (fun y => (c y)⁻¹) x| ≤ annularDensityThreshold := by
  have hB : IntegrableOn B (Ioi (0:ℝ)) := memLp_one_iff_integrable.mp
    ⟨mB.aestronglyMeasurable, hsmall.trans_lt ENNReal.ofReal_lt_top⟩
  apply annular_density_of_sound_envelope hm hcMin hc hB hB₀ hcB
  have h : (∫ s in Ioi (0:ℝ), B s) = (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hB₀) hB.1, eLpNorm_one_eq_lintegral_enorm]
    exact congrArg ENNReal.toReal (lintegral_congr fun s => (Real.enorm_of_nonneg (hB₀ s)).symm)
  rw [h, ← ENNReal.toReal_ofReal (mul_nonneg hm.le annularDensityThreshold_pos.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall

end ChaplyginBlowup.Helmholtz
