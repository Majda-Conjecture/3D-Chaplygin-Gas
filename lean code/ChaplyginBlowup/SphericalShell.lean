import ChaplyginBlowup.NewtonianFlux
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Integrate the surface term with respect to the radius, scaling Euclidean surface measure on the unit sphere to each sphere. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

private abbrev Sphere := Metric.sphere (0 : Space) 1
private abbrev Rad := Ioi (0 : ℝ)

def surfaceMeasure (r : ℝ) : Measure Space :=
  ENNReal.ofReal (r^2) • (volume : Measure Space).toSphere.map
    (fun ω : Sphere => r • (ω : Space))

private theorem ray_measurable (r : ℝ) : Measurable (fun ω : Sphere => r • (ω : Space)) := by
  have hc : Continuous (fun x : Space => r • x) := continuous_const_smul r
  exact (hc.comp continuous_subtype_val).measurable

theorem surface_integral (r : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂surfaceMeasure r) =
      ENNReal.ofReal (r^2) * ∫⁻ ω : Sphere, f (r • (ω : Space)) ∂(volume : Measure Space).toSphere := by
  simp only [surfaceMeasure,lintegral_smul_measure,smul_eq_mul]
  exact congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (r^2)*z)
    (lintegral_map (μ := (volume : Measure Space).toSphere) hf (ray_measurable r))

/-- Polar integration with Euclidean area on each actual radius-r sphere. -/
theorem polar_coarea {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, f x ∂surfaceMeasure r := by
  let μ : Measure Space := volume
  let e := homeomorphUnitSphereProd Space
  let m (r : ℝ) := ∫⁻ ω : Sphere, f (r • (ω : Space)) ∂μ.toSphere
  let F (p : Sphere × Rad) := f ((p.2 : ℝ) • (p.1 : Space))
  have mf : Measurable (fun p : ℝ × Sphere => f (p.1 • (p.2 : Space))) :=
    hf.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))
  have hm : Measurable m := mf.lintegral_prod_right' (ν := μ.toSphere)
  have hF : Measurable F := hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst))
  have hE (x : ({0}ᶜ : Set Space)) : F (e x) = f x.val := by
    have he (p : Sphere × Rad) : F p = f (e.symm p).val := by
      simp only [F,e,homeomorphUnitSphereProd_symm_apply_coe]
    rw [he,e.symm_apply_apply]
  have hFin : Module.finrank ℝ Space - 1 = 2 := by simp [Space]
  have polar : (∫⁻ x, f x ∂μ) = ∫⁻ r : Rad, m r ∂Measure.volumeIoiPow 2 := by
    calc
      _ = ∫⁻ x : ({0}ᶜ : Set Space), f x.val ∂μ.comap (↑) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
      _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1)) := by
        have he := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb e.measurableEmbedding F
        change (∫⁻ x : ({0}ᶜ : Set Space), F (e x) ∂μ.comap (↑)) = _ at he
        simpa only [hE] using he
      _ = _ := by rw [hFin,lintegral_prod_symm F hF.aemeasurable]
  have hrad : (∫⁻ r : Rad, m r ∂Measure.volumeIoiPow 2) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2)*m r := by
    let dens (r : Rad) := ENNReal.ofReal ((r : ℝ)^2)
    have hd : Measurable dens := (measurable_subtype_coe.pow_const 2).ennreal_ofReal
    have hg : Measurable (fun r : Rad => m (r : ℝ)) := hm.comp measurable_subtype_coe
    exact (lintegral_withDensity_eq_lintegral_mul (Measure.comap ((↑) : Rad → ℝ) volume) hd hg).trans
      (lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r^2)*m r))
  refine polar.trans (hrad.trans ?_)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r _
  exact (surface_integral r hf).symm

private theorem dir_norm (ω : Sphere) : ‖(ω : Space)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using ω.property

theorem radial_coarea {f : Space → ℝ≥0∞} {b : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hb : Measurable b) :
    (∫⁻ x : Space, b ‖x‖ * f x) =
      ∫⁻ r in Ioi (0 : ℝ), b r * ∫⁻ x, f x ∂surfaceMeasure r := by
  have hbf : Measurable (fun x : Space => b ‖x‖ * f x) := (hb.comp continuous_norm.measurable).mul hf
  refine (polar_coarea hbf).trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫⁻ x : Space, b ‖x‖ * f x ∂surfaceMeasure r) = b r * ∫⁻ x, f x ∂surfaceMeasure r
  rw [surface_integral r hbf,surface_integral r hf]
  simp only [norm_smul,Real.norm_of_nonneg (le_of_lt hr),dir_norm,mul_one]
  have hdir : Measurable (fun ω : Sphere => f (r • (ω : Space))) :=
    hf.comp (ray_measurable r)
  rw [lintegral_const_mul'' (b r) hdir.aemeasurable]
  ac_rfl

/-- The r⁻² surface integral averaged over S ≤ r < 2S equals the volume integral
on that annulus with factor |x|⁻². Division of both sides by S gives the paper formula. -/
theorem shell_surface_average {S : ℝ} (hS : 0 < S) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in (fun x : Space => ‖x‖) ⁻¹' Ico S (2*S), (ENNReal.ofReal (‖x‖^2))⁻¹ * f x) =
      ∫⁻ r in Ico S (2*S), (ENNReal.ofReal (r^2))⁻¹ * ∫⁻ x, f x ∂surfaceMeasure r := by
  classical
  let I := Ico S (2*S)
  let b := I.indicator (fun r : ℝ => (ENNReal.ofReal (r^2))⁻¹)
  have hI : MeasurableSet I := measurableSet_Ico
  have hb : Measurable b := ((measurable_id.pow_const 2).ennreal_ofReal.inv).indicator hI
  have hl (x : Space) : b ‖x‖ * f x =
      ((fun y : Space => ‖y‖) ⁻¹' I).indicator (fun y => (ENNReal.ofReal (‖y‖^2))⁻¹ * f y) x := by
    by_cases h : ‖x‖ ∈ I <;> simp [b,h]
  have hr (r : ℝ) : b r * (∫⁻ x, f x ∂surfaceMeasure r) =
      I.indicator (fun s => (ENNReal.ofReal (s^2))⁻¹ * ∫⁻ x, f x ∂surfaceMeasure s) r := by
    by_cases h : r ∈ I <;> simp [b,h]
  have hs : I ⊆ Ioi (0:ℝ) := fun _ hx => hS.trans_le hx.1
  have he := radial_coarea hf hb
  simp only [hl,hr,lintegral_indicator (continuous_norm.measurable hI),
    setLIntegral_indicator hI,inter_eq_left.mpr hs] at he
  exact he

theorem averaged_surface_term {S : ℝ} (hS : 0 < S) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (ENNReal.ofReal S)⁻¹ * (∫⁻ r in Ico S (2*S), (ENNReal.ofReal (r^2))⁻¹ * ∫⁻ x, f x ∂surfaceMeasure r) =
      (ENNReal.ofReal S)⁻¹ * ∫⁻ x in (fun x : Space => ‖x‖) ⁻¹' Ico S (2*S),
        (ENNReal.ofReal (‖x‖^2))⁻¹ * f x :=
  congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal S)⁻¹*z) (shell_surface_average hS hf).symm

end ChaplyginBlowup.Acoustic
