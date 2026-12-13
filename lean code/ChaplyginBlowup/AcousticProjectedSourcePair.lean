import ChaplyginBlowup.AcousticMassSourceSplits
import ChaplyginBlowup.L2BochnerFubini

/-! Ordinary and radial-weighted sources use the same mass projection.
Splitting is performed on the actual vector drive before taking its potential. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Dyadic Helmholtz

private theorem unit_componentNorm {E : Type*} [NormedAddCommGroup E] (f : Unit → SpaceTime → E) :
    componentNorm f = fun z => ‖f () z‖ := by
  funext z
  simp [componentNorm,Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 5300000 in
theorem exists_projected_acousticSource (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (p : SpaceTime → ℝ) (F : SpaceTime → Space)
    (hp : AEStronglyMeasurable p (τ.prod volume)) (hF : AEStronglyMeasurable F (τ.prod volume))
    (h₂ : ∀ᵐ t ∂τ, MemLp (fun x => F (t,x)) 2 volume) :
    ∃ H : Variables ℝ, H.p = p ∧ H.Sobolev τ ∧ IsMassSource τ ρ F H ∧
      ordinaryNorm τ H.kinetic ≤ ordinaryNorm τ p + ENNReal.ofReal massEstimateConstant * ordinaryNorm τ F ∧
      sourceNorm τ H.kinetic ≤ sourceNorm τ p + ENNReal.ofReal massEstimateConstant * sourceNorm τ F := by
  obtain ⟨U,L,g,hU,hO,hS⟩ := family_mass_acoustic_sources (A := Unit) τ h₀ hρ hb
    (fun _ => p) (fun _ => F) (fun _ => hp) (fun _ => hF) (fun _ => h₂)
  obtain ⟨hP,hUS,hE,hRep⟩ := hU ()
  refine ⟨U (),hP,hUS,hRep.mono (fun t ht => ⟨L () t,g () t,hE t,ht⟩),?_,?_⟩
  · simpa only [familyKinetic,unit_componentNorm,ordinaryNorm,eLpNorm_norm] using hO
  · simpa only [familyKinetic,unit_componentNorm,sourceNorm,shellL2,eLpNorm_norm] using hS

theorem exists_projected_acousticSplit (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (H : Variables ℝ) (hH : H.Sobolev τ) {F K : SpaceTime → Space} (hM : IsMassSource τ ρ (F+K) H)
    (f k : SpaceTime → ℝ) (hf : AEStronglyMeasurable f (τ.prod volume))
    (hk : AEStronglyMeasurable k (τ.prod volume))
    (hF : MemLp F 2 (τ.prod (volume : Measure Space)))
    (hK : MemLp K 2 (τ.prod (volume : Measure Space))) :
    ∃ P Q : Variables ℝ, P.Sobolev τ ∧ Q.Sobolev τ ∧ P.p = f ∧ Q.p = k ∧
      H.potential =ᵐ[τ.prod volume] P.potential+Q.potential ∧
      ordinaryNorm τ P.kinetic ≤ ordinaryNorm τ f+ENNReal.ofReal massEstimateConstant*ordinaryNorm τ F ∧
      sourceNorm τ Q.kinetic ≤ sourceNorm τ k+ENNReal.ofReal massEstimateConstant*sourceNorm τ K := by
  obtain ⟨P,hP,hPS,hPM,hNormP,_⟩ := exists_projected_acousticSource τ h₀ hρ hb f F hf hF.1
    ((l2Slice_ae hF).mono fun t ht => (Lp.memLp (l2Slice volume F t)).ae_eq ht)
  obtain ⟨Q,hQ,hQS,hQM,_,hNormQ⟩ := exists_projected_acousticSource τ h₀ hρ hb k K hk hK.1
    ((l2Slice_ae hK).mono fun t ht => (Lp.memLp (l2Slice volume K t)).ae_eq ht)
  have hρs (t : ℝ) : AEMeasurable (ρ t) volume := (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hHalf (t : ℝ) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  exact ⟨P,Q,hPS,hQS,hP,hQ,hM.potential_ae_eq h₀ hρs hHalf (hPM.add h₀ hρs hHalf hQM)
    hH.potential_meas (hPS.potential_meas.add hQS.potential_meas),hNormP,hNormQ⟩

end ChaplyginBlowup.Acoustic
