import ChaplyginBlowup.SourceStability
import ChaplyginBlowup.SpacetimeRepresentative
import ChaplyginBlowup.SpacetimeSections

/-! The estimates in both source norms use the same density and the same homogeneous Sobolev potential.
They apply to every jointly measurable source whose spatial slices belong to L² for almost every time. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Helmholtz
open ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

/-- Existence of actual joint representatives, together with both source estimates
for the same weak solution. -/
theorem annular_source_exists [SFinite τ] {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
    let g := fun t => sourceGradient (a t) (H t)
    (∀ t, SolvesMassEquation (ρ t) (H t) (potentialOf (g t),(g t).val)) ∧
    ∃ (F G : ι × Space → Space) (U : ι × Space → ℝ),
      StronglyMeasurable F ∧ StronglyMeasurable G ∧ StronglyMeasurable U ∧
      (∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t) ∧
      (∀ᵐ t ∂τ, (fun x => G (t,x)) =ᵐ[volume] (g t).val) ∧
      (∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖) ∧
      sourceNorm τ G + sourceNorm τ U ≤ (9 * ENNReal.ofReal (4*sourceProjectionConstant)) * sourceNorm τ F := by
  let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
    ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
  let g := fun t => sourceGradient (a t) (H t)
  obtain ⟨hw,_,hm,hr,_⟩ := annular_source_physical τ h₀ hρ hb hH
  obtain ⟨F,mF,hF⟩ := exists_vector_representative τ hH
  obtain ⟨G,mG,hG⟩ := exists_vector_representative τ hm
  obtain ⟨U,mU,hU⟩ := exists_scalar_representative τ hr
  have hq : ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖ :=
    hU.mono fun t he => he.trans (radialPotential_ae (g t))
  exact ⟨hw, F,G,U, mF,mG,mU, hF,hG,hq, annular_source_representatives τ h₀ hρ hb hH
    mF.aestronglyMeasurable mG.aestronglyMeasurable mU.aestronglyMeasurable hF hG hq⟩

/-- L¹ in time of the actual spatial L² norm, defined also for infinite input. -/
def ordinaryNorm {E : Type*} [NormedAddCommGroup E] (F : ι × Space → E) : ℝ≥0∞ :=
  ∫⁻ t, eLpNorm (fun x => F (t,x)) 2 volume ∂τ

def massEstimateConstant : ℝ := max 9 (9*(4*sourceProjectionConstant))

theorem massEstimateConstant_pos : 0 < massEstimateConstant :=
  (by norm_num : (0:ℝ) < 9).trans_le (le_max_left ..)

private theorem ordinaryNorm_repr {E : Type*} [NormedAddCommGroup E]
    (F : ι × Space → E) (H : ι → Lp E 2 (volume : Measure Space))
    (h : ∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t) :
    ordinaryNorm τ F = ∫⁻ t, ‖H t‖ₑ ∂τ := by
  apply lintegral_congr_ae
  filter_upwards [h] with t ht
  exact (eLpNorm_congr_ae (p := 2) ht).trans (Lp.enorm_def (H t)).symm

set_option maxHeartbeats 600000 in
private theorem ordinary_physical_bound {a : ι → SmallCoefficient} {H : ι → VelocityL2}
    {F G : ι × Space → Space} {U : ι × Space → ℝ}
    (hF : ∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t)
    (hG : ∀ᵐ t ∂τ, (fun x => G (t,x)) =ᵐ[volume] (sourceGradient (a t) (H t)).val)
    (hU : ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] radialPotential (sourceGradient (a t) (H t))) :
    ordinaryNorm τ G + ordinaryNorm τ U ≤ 9 * ordinaryNorm τ F := by
  let g := fun t => sourceGradient (a t) (H t)
  have estimate (t : ι) : ‖(g t).val‖ₑ ≤ 3 * ‖H t‖ₑ ∧ ‖radialPotential (g t)‖ₑ ≤ 6 * ‖H t‖ₑ := by
    have hg : ‖(g t).val‖ ≤ 3 * ‖H t‖ := normalized_bound _ _
    have hu : ‖radialPotential (g t)‖ ≤ 6 * ‖H t‖ := by linarith only [radialPotential_bound (g t),hg]
    exact ⟨by simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ofReal_norm,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hg,
      by simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ofReal_norm,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu⟩
  rw [ordinaryNorm_repr τ G (fun t => (g t).val) hG,
    ordinaryNorm_repr τ U (fun t => radialPotential (g t)) hU,ordinaryNorm_repr τ F H hF]
  have hg := (lintegral_mono (μ := τ) fun t => (estimate t).1).trans_eq
    (lintegral_const_mul' (μ := τ) 3 (fun t => ‖H t‖ₑ) (by norm_num))
  have hu := (lintegral_mono (μ := τ) fun t => (estimate t).2).trans_eq
    (lintegral_const_mul' (μ := τ) 6 (fun t => ‖H t‖ₑ) (by norm_num))
  calc
    _ ≤ _ := add_le_add hg hu
    _ = _ := by rw [← add_mul]; norm_num

/-- The two coupled estimates, all physical representatives, and uniqueness in
the homogeneous energy space under the same positive, fixed density threshold.
The limit results for these same operators are annular_source_limit and ordinary_source_limit. -/
theorem lemma_3_1 [SFinite τ] {ρ : ι → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0)
    (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (F : ι × Space → Space) (hF : AEStronglyMeasurable F (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, MemLp (fun x => F (t,x)) 2 volume) :
    ∃ (H : ι → VelocityL2) (g : ι → gradientSpace (volume : Measure Space))
      (G : ι × Space → Space) (U : ι × Space → ℝ),
      StronglyMeasurable H ∧ AEStronglyMeasurable (fun t => potentialOf (g t)) τ ∧
      StronglyMeasurable G ∧ StronglyMeasurable U ∧
      (∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t) ∧
      (∀ᵐ t ∂τ, (fun x => G (t,x)) =ᵐ[volume] (g t).val) ∧
      (∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖) ∧
      (∀ t, SolvesMassEquation (ρ t) (H t) (potentialOf (g t),(g t).val) ∧
        ∀ z, SolvesMassEquation (ρ t) (H t) z → z = (potentialOf (g t),(g t).val)) ∧
      (∀ᵐ t ∂τ, ∀ φ : ScalarTest, (∫ x, ρ t x * ⟪F (t,x) - G (t,x),gradient φ x⟫) = 0) ∧
      ordinaryNorm τ G + ordinaryNorm τ U ≤ ENNReal.ofReal massEstimateConstant * ordinaryNorm τ F ∧
      sourceNorm τ G + sourceNorm τ U ≤ ENNReal.ofReal massEstimateConstant * sourceNorm τ F := by
  obtain ⟨H,mH,hHH⟩ := exists_velocity_sections τ hF hs
  have hrep : ∀ᵐ t ∂τ, (fun x => F (t,x)) =ᵐ[volume] H t :=
    hHH.mono fun _ ht => ht.symm
  let half := fun t => (hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  let hm (t : ι) : AEMeasurable (ρ t) volume :=
    (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  let a := fun t => densityCoefficient (ρ t) (hm t) (half t)
  let g := fun t => sourceGradient (a t) (H t)
  obtain ⟨hw,mp,mg,mr,_⟩ := annular_source_physical τ h₀ hρ hb mH.aestronglyMeasurable
  obtain ⟨G,mG,eG⟩ := exists_vector_representative τ mg
  obtain ⟨U,mU,eU⟩ := exists_scalar_representative τ mr
  have eQ : ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖ :=
    eU.mono fun t ht => ht.trans (radialPotential_ae (g t))
  refine ⟨H,g,G,U,mH,mp,mG,mU,hrep,eG,eQ,?_,?_,?_,?_⟩
  · intro t
    exact ⟨hw t, fun z hz => (existsUnique_mass_equation (h₀ t) (hm t) (half t) (H t)).unique hz (hw t)⟩
  · filter_upwards [hrep,eG] with t ht ht'
    intro φ
    apply Eq.trans _ ((hw t).2 φ)
    apply integral_congr_ae
    filter_upwards [ht,ht'] with x hx hx'
    change F (t,x) = H t x at hx
    change G (t,x) = (g t).val x at hx'
    rw [hx,hx']
  · apply (ordinary_physical_bound τ (a := a) hrep eG eU).trans
    apply mul_le_mul_left _ _
    simpa only [massEstimateConstant,ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (le_max_left (9:ℝ) (9*(4*sourceProjectionConstant)))
  · apply (annular_source_representatives τ h₀ hρ hb mH.aestronglyMeasurable hF mG.aestronglyMeasurable
      mU.aestronglyMeasurable hrep eG eQ).trans
    apply mul_le_mul_left _ _
    simpa only [massEstimateConstant,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (le_max_right (9:ℝ) (9*(4*sourceProjectionConstant)))

end ChaplyginBlowup.Helmholtz
