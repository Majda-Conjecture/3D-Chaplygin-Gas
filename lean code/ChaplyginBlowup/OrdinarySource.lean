import ChaplyginBlowup.PhysicalDensity
import ChaplyginBlowup.Hardy
import ChaplyginBlowup.MeasurableDensity

/-! The L¹ₜL²ₓ estimate for the mass-weighted potential with a density jointly measurable in space and time. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Helmholtz

private abbrev Gradients := gradientSpace (volume : Measure Space)
abbrev ScalarL2 := Lp ℝ 2 (volume : Measure Space)

private theorem potential_exists (g : Gradients) : ∃! u : Potential, (u,g.val) ∈ homogeneousSpace volume :=
  unique_potential volume 1 (by simp) g.property

def potentialOf (g : gradientSpace (volume : Measure Space)) : Potential := (potential_exists g).choose

theorem potentialOf_mem (g : Gradients) : (potentialOf g,g.val) ∈ homogeneousSpace volume :=
  (potential_exists g).choose_spec.1

private theorem radial_mem (g : Gradients) : MemLp (fun x => potentialOf g x / ‖x‖) 2 volume := by
  refine ⟨((Lp.aestronglyMeasurable (potentialOf g)).aemeasurable.div continuous_norm.aemeasurable).aestronglyMeasurable, ?_⟩
  exact (Hardy.homogeneous_hardy (potentialOf_mem g)).trans_lt (by finiteness)

/-- The L² equivalence class represented by the quotient u/‖x‖. -/
def radialPotential (g : gradientSpace (volume : Measure Space)) : ScalarL2 := (radial_mem g).toLp _

theorem radialPotential_ae (g : Gradients) :
    (radialPotential g : Space → ℝ) =ᵐ[volume] fun x => potentialOf g x / ‖x‖ := (radial_mem g).coeFn_toLp

theorem radialPotential_norm (g : Gradients) :
    ‖radialPotential g‖ = (eLpNorm (fun x => potentialOf g x / ‖x‖) 2 volume).toReal :=
  Lp.norm_toLp _ (radial_mem g)

theorem radialPotential_bound (g : Gradients) : ‖radialPotential g‖ ≤ 2 * ‖g.val‖ := by
  have he := ENNReal.toReal_mono (show 2 * ‖g.val‖ₑ ≠ ∞ by finiteness)
    (Hardy.homogeneous_hardy (potentialOf_mem g))
  simpa [radialPotential, Lp.norm_toLp, ENNReal.toReal_mul] using he

theorem potentialOf_continuous : Continuous potentialOf := by
  obtain ⟨C,hC⟩ := potential_estimate volume 1 (by simp)
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro g j
  have he := hC _ ((homogeneousSpace volume).sub_mem (potentialOf_mem g) (potentialOf_mem j))
  simpa only [dist_eq_norm, Submodule.coe_norm, Submodule.coe_sub, Prod.fst_sub, Prod.snd_sub] using he

theorem radialPotential_continuous : Continuous radialPotential := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro g j
  have hp := (homogeneousSpace volume).sub_mem (potentialOf_mem g) (potentialOf_mem j)
  have hHardy : eLpNorm (fun x => (potentialOf g - potentialOf j) x / ‖x‖) 2 volume ≤
      2 * ‖g.val-j.val‖ₑ := Hardy.homogeneous_hardy hp
  have hRep : ((radialPotential g - radialPotential j : ScalarL2) : Space → ℝ) =ᵐ[volume]
      fun x => (potentialOf g - potentialOf j) x / ‖x‖ := by
    filter_upwards [Lp.coeFn_sub (radialPotential g) (radialPotential j), radialPotential_ae g,
      radialPotential_ae j, Lp.coeFn_sub (potentialOf g) (potentialOf j)] with x hx h₁ h₂ h₃
    simp only [Pi.sub_apply] at hx h₃
    rw [hx,h₁,h₂,h₃,sub_div]
  rw [← eLpNorm_congr_ae hRep, ← Lp.enorm_def] at hHardy
  have he := ENNReal.toReal_mono (show 2 * ‖g.val-j.val‖ₑ ≠ ∞ by finiteness) hHardy
  simpa [dist_eq_norm, ENNReal.toReal_mul] using he

def sourceGradient (a : SmallCoefficient) (H : VelocityL2) : gradientSpace (volume : Measure Space) :=
  ⟨normalizedProjection a H, normalized_mem a H⟩

theorem ordinary_source_bound {ι : Type*} [MeasurableSpace ι] {τ : Measure ι}
    {a : ι → SmallCoefficient} {A : ι × Space → ℝ} (hA : Measurable A)
    (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x))
    {H : ι → VelocityL2} (hH : Integrable H τ) :
    let g := fun t => sourceGradient (a t) (H t)
    (∀ t, SolvesPotential (a t) (H t) (potentialOf (g t),(g t).val)) ∧
    AEStronglyMeasurable (fun t => potentialOf (g t)) τ ∧
    Integrable (fun t => (g t).val) τ ∧ Integrable (fun t => radialPotential (g t)) τ ∧
    (∫ t, ‖(g t).val‖ ∂τ) + (∫ t, ‖radialPotential (g t)‖ ∂τ) ≤ 9 * ∫ t, ‖H t‖ ∂τ := by
  let g := fun t => sourceGradient (a t) (H t)
  have hG : AEStronglyMeasurable (fun t => (g t).val) τ := measurable_normalized_gradient hA ha hH.1
  have hg : AEStronglyMeasurable g τ := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hG
  have hDom := hH.norm.const_mul (3:ℝ)
  have hGpt : ∀ᵐ t ∂τ, ‖(g t).val‖ ≤ 3 * ‖H t‖ := Eventually.of_forall fun t => normalized_bound _ _
  have hGi : Integrable (fun t => (g t).val) τ := hDom.mono' hG hGpt
  have hGb := integral_mono_ae hGi.norm hDom hGpt
  rw [integral_const_mul] at hGb
  have hb : ∀ᵐ t ∂τ, ‖radialPotential (g t)‖ ≤ 2 * ‖(g t).val‖ := Eventually.of_forall fun t => radialPotential_bound _
  have hi : Integrable (fun t => radialPotential (g t)) τ :=
    (hGi.norm.const_mul 2).mono' (radialPotential_continuous.comp_aestronglyMeasurable hg) hb
  have hr := integral_mono_ae hi.norm (hGi.norm.const_mul 2) hb
  rw [integral_const_mul] at hr
  refine ⟨fun t => normalized_solves (potentialOf_mem (g t)),
    potentialOf_continuous.comp_aestronglyMeasurable hg, hGi, hi, ?_⟩
  change (∫ t, ‖(g t).val‖ ∂τ) + (∫ t, ‖radialPotential (g t)‖ ∂τ) ≤ _
  linarith only [hr,hGb]

/-- Estimate the gradient and the radial quotient of the potential for the physical density. The time measure τ may be Lebesgue measure restricted to any interval. -/
theorem ordinary_source_physical {ι : Type*} [MeasurableSpace ι] {τ : Measure ι} {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {H : ι → VelocityL2} (hH : Integrable H τ) :
    let g := fun t => sourceGradient
      (densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable (hb t)) (H t)
    (∀ t, SolvesMassEquation (ρ t) (H t) (potentialOf (g t),(g t).val)) ∧
    AEStronglyMeasurable (fun t => potentialOf (g t)) τ ∧
    Integrable (fun t => (g t).val) τ ∧ Integrable (fun t => radialPotential (g t)) τ ∧
    (∫ t, ‖(g t).val‖ ∂τ) + (∫ t, (eLpNorm (fun x => potentialOf (g t) x / ‖x‖) 2 volume).toReal ∂τ) ≤
      9 * ∫ t, ‖H t‖ ∂τ := by
  have hs (t : ι) : AEMeasurable (ρ t) volume :=
    (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  let A (p : ι × Space) := relativeDensity (ρ p.1) p.2
  have hA : Measurable A :=
    (hρ.div (hρ.comp (measurable_fst.prodMk measurable_const))).sub_const 1
  let a := fun t => densityCoefficient (ρ t) (hs t) (hb t)
  have ha (t : ι) : ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x) :=
    densityCoefficient_ae (ρ t) (hs t) (hb t)
  obtain ⟨hw,hm,hg,hr,he⟩ := ordinary_source_bound hA ha hH
  refine ⟨fun t => (solves_iff_physical (h₀ t) (hs t) (hb t) (H t) _).mp (hw t), hm, hg, hr, ?_⟩
  simpa only [radialPotential_norm] using he

end ChaplyginBlowup.Helmholtz
