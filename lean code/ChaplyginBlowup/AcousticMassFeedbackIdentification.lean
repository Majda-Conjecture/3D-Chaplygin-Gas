import ChaplyginBlowup.AcousticMassSourceIdentification
import ChaplyginBlowup.AcousticMassFeedback

/-! The feedback in the symmetric energy equation is exactly the mass
potential of the drive minus the physical skew term. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 6700000 in
theorem acousticMassFeedback_identification {T : ℝ} (hT : 0 < T)
    {ρ : ℝ → Space → ℝ} (hρ₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {Ω : ℝ → Space → Space →L[ℝ] Space} (hΩ : ∀ t, MemLp (Ω t) ⊤ (volume : Measure Space))
    (R : ℝ → EnergySpace →L[ℝ] EnergySpace) (hR : ContinuousOn R (Icc 0 T))
    (hRRep : ∀ t, R t = acousticMassFeedback
      (densityCoefficient (ρ t) (hρ t) (hSmall t)) (spatialCoefficientL2 (hΩ t)))
    (W : Trace T EnergySpace) (F G : TimeL2 T EnergySpace)
    (f : TimeL2 T ScalarL2) (J : TimeL2 T SpatialL2)
    {f₀ c : SpaceTime → ℝ} {J₀ : SpaceTime → Space}
    (hf : ∀ᵐ t ∂timeMeasure T, (fun x => f₀ (t,x)) =ᵐ[volume] f t)
    (hJ : ∀ᵐ t ∂timeMeasure T, (fun x => J₀ (t,x)) =ᵐ[volume] J t)
    (hFm : ∀ᵐ t ∂timeMeasure T, acousticScalarL2 (F t) = f t ∧
      ∃ g : gradientSpace (volume : Measure Space), acousticVectorL2 (F t) = g.val ∧
        SolvesMassEquation (ρ t) (J t) (potentialOf g,g.val))
    (hG : G = F + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le W))
    (U H : Variables ℝ) (hHs : H.Sobolev (timeMeasure T))
    (hU : ∀ t : Icc 0 T, (fun x => U.q (t,x)) =ᵐ[volume] acousticVectorL2 (W t))
    (hf₀ : AEStronglyMeasurable f₀ ((timeMeasure T).prod (volume : Measure Space)))
    (hc : AEMeasurable c ((timeMeasure T).prod (volume : Measure Space))) :
    let P := (productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))).symm G
    H.p = (fun z => (c z^2)⁻¹*(P z).fst) → H.q = (fun z => (P z).snd) →
    IsMassSource (timeMeasure T) ρ (fun z => J₀ z-Ω z.1 z.2 (U.q z)) H ∧
      H.p =ᵐ[(timeMeasure T).prod (volume : Measure Space)] fun z => (c z^2)⁻¹*f₀ z := by
  intro P hHp hHq
  let μ := timeMeasure T
  let Y := traceToLp hT.le W
  let Q := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) Y
  let a (t : ℝ) := densityCoefficient (ρ t) (hρ t) (hSmall t)
  let V (t : ℝ) := W (projIcc 0 T hT.le t)
  let Ω' (t : ℝ) := spatialCoefficientL2 (hΩ t)
  let K (t : ℝ) := J t-Ω' t (acousticVectorL2 (V t))
  have hTime : ∀ᵐ t ∂μ, G t = F t+acousticMassFeedback (a t) (Ω' t) (V t) := by
    filter_upwards [Lp.coeFn_add F Q,boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hR) Y,
      traceToLp_ae hT.le W] with t h₁ h₂ h₃
    change (F+Q) t = F t+Q t at h₁
    rw [hG,h₁,show Q t = R t (Y t) from h₂,show Y t = V t from h₃,hRRep]
  have hPhysical : ∀ᵐ t ∂μ, acousticScalarL2 (G t) = f t ∧
      ∃ g : gradientSpace (volume : Measure Space), acousticVectorL2 (G t) = g.val ∧
        SolvesMassEquation (ρ t) (K t) (potentialOf g,g.val) := by
    filter_upwards [hTime,hFm] with t he hF
    obtain ⟨hScalar,g,hVec,hEq⟩ := hF
    let g' : gradientSpace (volume : Measure Space) := ⟨normalizedProjection (a t) (J t),normalized_mem _ _⟩
    have he' : SolvesMassEquation (ρ t) (J t) (potentialOf g',g'.val) :=
      (solves_iff_physical (hρ₀ t) (hρ t) (hSmall t) _ _).1 (normalized_solves (potentialOf_mem g'))
    have hUnique := (existsUnique_mass_equation (hρ₀ t) (hρ t) (hSmall t) (J t)).unique hEq he'
    have hN : acousticVectorL2 (F t) = normalizedProjection (a t) (J t) :=
      hVec.trans (congrArg Prod.snd hUnique)
    have h := acousticMassFeedback_total_massEquation (hρ₀ t) (hρ t) (hSmall t)
      (Ω' t) (F t) (V t) (J t) hN
    rw [he]
    exact ⟨h.1.trans hScalar,h.2⟩
  have hRep : ∀ᵐ t ∂μ, (fun x => J₀ (t,x)-Ω t x (U.q (t,x))) =ᵐ[volume] K t := by
    filter_upwards [hJ,ae_restrict_mem measurableSet_Ioc] with t hJt ht
    have ht' := Ioc_subset_Icc_self ht
    have hUt : (fun x => U.q (t,x)) =ᵐ[volume] acousticVectorL2 (V t) := by
      simpa only [V,projIcc_of_mem _ ht'] using hU ⟨t,ht'⟩
    filter_upwards [hJt,hUt,spatialCoefficientL2_ae (hΩ t) (acousticVectorL2 (V t)),
      Lp.coeFn_sub (J t) (Ω' t (acousticVectorL2 (V t)))] with x h₁ h₂ h₃ h₄
    change J₀ (t,x)-Ω t x (U.q (t,x)) = (J t-Ω' t (acousticVectorL2 (V t))) x
    rw [show (J t-Ω' t (acousticVectorL2 (V t))) x = J t x-Ω' t (acousticVectorL2 (V t)) x from h₄,
      h₁,h₂,show Ω' t (acousticVectorL2 (V t)) x = _ from h₃]
  refine ⟨IsMassSource.of_acousticEnergyForce G K H hHs hHq hRep
    (hPhysical.mono fun _ h => h.2),?_⟩
  have hSlice : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure Space),
      H.p (t,x) = (c (t,x)^2)⁻¹*f₀ (t,x) := by
    filter_upwards [hf,hPhysical,joint_representative_ae G] with t ht hgt hGt
    filter_upwards [ht,hGt,acousticScalarL2_ae (G t)] with x h₁ h₂ h₃
    rw [hHp]
    change (c (t,x)^2)⁻¹ * (P (t,x)).fst = (c (t,x)^2)⁻¹*f₀ (t,x)
    rw [← show G t x = P (t,x) from h₂]
    change (c (t,x)^2)⁻¹ * (G t x).ofLp.1 = _
    rw [← h₃,hgt.1,h₁]
  let S (z : SpaceTime) := (c z^2)⁻¹*f₀ z
  have hS : AEStronglyMeasurable S (μ.prod volume) :=
    (((hc.pow_const 2).inv).aestronglyMeasurable).mul hf₀
  exact ae_eq_of_timeSlices hHs.p_meas hS hSlice

end ChaplyginBlowup.Acoustic
