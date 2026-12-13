import ChaplyginBlowup.AnnularMassSource

/-! Compare two sources at fixed density and pass the estimates from smooth approximations to the given source. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace ChaplyginBlowup.Helmholtz
open ChaplyginBlowup.Dyadic
private abbrev Gradients := gradientSpace (volume : Measure Space)

theorem radialPotential_sub (g h : Gradients) :
    radialPotential (g-h) = radialPotential g - radialPotential h := by
  have hp : (potentialOf g - potentialOf h, (g-h).val) ∈ homogeneousSpace volume :=
    (homogeneousSpace volume).sub_mem (potentialOf_mem g) (potentialOf_mem h)
  have he : potentialOf (g-h) = potentialOf g - potentialOf h :=
    (unique_potential volume 1 (by simp) (g-h).property).unique (potentialOf_mem _) hp
  apply Lp.ext
  filter_upwards [radialPotential_ae (g-h),radialPotential_ae g,radialPotential_ae h,
    Lp.coeFn_sub (radialPotential g) (radialPotential h), Lp.coeFn_sub (potentialOf g) (potentialOf h)]
    with x hx h₁ h₂ h₃ h₄
  rw [hx,he,h₄,h₃,Pi.sub_apply,Pi.sub_apply,h₁,h₂,sub_div]

theorem sourceGradient_sub (a : SmallCoefficient) (H K : VelocityL2) :
    sourceGradient a (H-K) = sourceGradient a H - sourceGradient a K :=
  Subtype.ext (map_sub (normalizedProjection a) H K)

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)
/-- Continuity under source-norm convergence, with the limit source represented by spatial L² slices
as specified in the statement of the manuscript. -/
theorem annular_source_limit {ρ : ι → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0)
    (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {F : ℕ → ι → VelocityL2} {H : ι → VelocityL2} (hm : ∀ n, AEStronglyMeasurable (F n) τ)
    (hH : AEStronglyMeasurable H τ)
    (ht : Tendsto (fun n => fieldSourceNorm τ (fun t => F n t - H t)) atTop (𝓝 0)) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
    let g := fun t => sourceGradient (a t) (H t)
    let gₙ := fun (n : ℕ) t => sourceGradient (a t) (F n t)
    Tendsto (fun n => fieldSourceNorm τ (fun t => (gₙ n t).val - (g t).val) +
      fieldSourceNorm τ (fun t => radialPotential (gₙ n t) - radialPotential (g t))) atTop (𝓝 0) := by
  let K : ℝ≥0∞ := 9 * ENNReal.ofReal (4*sourceProjectionConstant)
  have htop : K ≠ ∞ := by dsimp [K]; finiteness
  have hz : Tendsto (fun n => K * fieldSourceNorm τ (fun t => F n t - H t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul htop).tendsto 0).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => bot_le)
  refine Eventually.of_forall fun n => ?_
  have hh := (annular_source_physical τ h₀ hρ hb ((hm n).sub hH)).2.2.2.2
  have hsub : F n - H = (fun t => F n t - H t) := rfl
  change _ ≤ 9 * ENNReal.ofReal (4*sourceProjectionConstant) *
    fieldSourceNorm τ (fun t => F n t - H t)
  simpa only [hsub,sourceGradient_sub,Submodule.coe_sub,radialPotential_sub] using hh

/-- Stability of both quantities in L¹(I;L²), for the same weak solution as
in the annular estimate. -/
theorem ordinary_source_limit {ρ : ι → Space → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {F : ℕ → ι → VelocityL2} {H : ι → VelocityL2} (hm : ∀ n, Integrable (F n) τ)
    (hH : Integrable H τ)
    (ht : Tendsto (fun n => ∫ t, ‖F n t - H t‖ ∂τ) atTop (𝓝 0)) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable (hb t)
    let g := fun t => sourceGradient (a t) (H t)
    let gₙ := fun (n : ℕ) t => sourceGradient (a t) (F n t)
    Tendsto (fun n => (∫ t, ‖(gₙ n t).val - (g t).val‖ ∂τ) +
      ∫ t, ‖radialPotential (gₙ n t) - radialPotential (g t)‖ ∂τ) atTop (𝓝 0) := by
  let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable (hb t)
  let A (p : ι × Space) := relativeDensity (ρ p.1) p.2
  have hA : Measurable A := (hρ.div (hρ.comp (measurable_fst.prodMk measurable_const))).sub_const 1
  have ha (t : ι) : ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x) := densityCoefficient_ae _ _ _
  have hz : Tendsto (fun n => 9 * ∫ t, ‖F n t - H t‖ ∂τ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 9
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _))
  refine Eventually.of_forall fun n => ?_
  have hh := (ordinary_source_bound hA ha ((hm n).sub hH)).2.2.2.2
  simpa only [Pi.sub_apply,sourceGradient_sub,Submodule.coe_sub,radialPotential_sub] using hh

end ChaplyginBlowup.Helmholtz
