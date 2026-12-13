import ChaplyginBlowup.AnnularHardy
import ChaplyginBlowup.AnnularMassGradient

/-! The same weak solution of the variable-density equation gives the annular source bounds for the gradient and for the potential divided by the radius. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ChaplyginBlowup.Helmholtz
open ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

theorem annular_source_physical {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
    let g := fun t => sourceGradient (a t) (H t)
    (∀ t, SolvesMassEquation (ρ t) (H t) (potentialOf (g t),(g t).val)) ∧
    AEStronglyMeasurable (fun t => potentialOf (g t)) τ ∧
    AEStronglyMeasurable (fun t => (g t).val) τ ∧ AEStronglyMeasurable (fun t => radialPotential (g t)) τ ∧
    fieldSourceNorm τ (fun t => (g t).val) + fieldSourceNorm τ (fun t => radialPotential (g t)) ≤
      (9 * ENNReal.ofReal (4*sourceProjectionConstant)) * fieldSourceNorm τ H := by
  let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
    ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
  let g := fun t => sourceGradient (a t) (H t)
  obtain ⟨hw,hm,hgrad⟩ := annular_gradient_physical τ h₀ hρ hb hH
  have hg : AEStronglyMeasurable g τ := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hm
  refine ⟨hw,potentialOf_continuous.comp_aestronglyMeasurable hg,hm,
    radialPotential_continuous.comp_aestronglyMeasurable hg,?_⟩
  let G := fieldSourceNorm τ (fun t => (g t).val)
  have hr := Hardy.annular_hardy τ g hg
  calc
    _ ≤ G + 8 * G := add_le_add_right hr G
    _ = 9 * G := by rw [show (9:ℝ≥0∞) = 1+8 by norm_num,add_mul,one_mul]
    _ ≤ 9 * (ENNReal.ofReal (4*sourceProjectionConstant) * fieldSourceNorm τ H) :=
      mul_le_mul_right hgrad _
    _ = _ := (mul_assoc _ _ _).symm

/-- The norm is precisely the one stated using product domains, for all joint
representatives of the source, the weak gradient, and the quotient of the L⁶ potential. -/
theorem annular_source_representatives [SFinite τ] {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ)
    {F G : ι × Space → Space} {U : ι × Space → ℝ}
    (hmF : AEStronglyMeasurable F (τ.prod volume)) (hmG : AEStronglyMeasurable G (τ.prod volume))
    (hmU : AEStronglyMeasurable U (τ.prod volume))
    (hF : ∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
    let g := fun t => sourceGradient (a t) (H t)
    (∀ᵐ t ∂τ, (fun x => G (t,x)) =ᵐ[volume] (g t).val) →
    (∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖) →
    sourceNorm τ G + sourceNorm τ U ≤ (9 * ENNReal.ofReal (4*sourceProjectionConstant)) * sourceNorm τ F := by
  intro a g hG hU
  have hq : ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] radialPotential (g t) := by
    filter_upwards [hU] with t ht
    exact ht.trans (radialPotential_ae (g t)).symm
  rw [← fieldSourceNorm_eq_sourceNorm τ _ F hmF hF,
    ← fieldSourceNorm_eq_sourceNorm τ _ G hmG hG,← fieldSourceNorm_eq_sourceNorm τ _ U hmU hq]
  exact (annular_source_physical τ h₀ hρ hb hH).2.2.2.2

end ChaplyginBlowup.Helmholtz
