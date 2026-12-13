import ChaplyginBlowup.AcousticMollifiedPhysicalFields
import ChaplyginBlowup.AcousticSpatialFluxSplit

/-! The residual sources of the integrated weak laws are the exact
ordinary source, original flux commutator and separately mollified annular source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2600000 in
/-- Substitute the original cutoff fields into the conservative flux split
of the same convolved trace. The annular inputs occur only by convolution. -/
theorem Variables.Sobolev.spatialConvolution_cutoffTrace_forcing {T : ℝ} (hT : 0 ≤ T)
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (P Ψ : Trace T ScalarL2) (κ : ScalarTest) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => cutField χ U.p (t,x)) =ᵐ[volume] traceToLp hT P t)
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => cutField χ U.potential (t,x)) =ᵐ[volume] traceToLp hT Ψ t)
    {c f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let p (z : SpaceTime) := cutField χ U.p z
    let q (z : SpaceTime) := localizedGradient χ U.potential U.q z
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (q z) (p z)
    let B (z : SpaceTime) := scalarFlux (c z) (v z) (q z) (p z)
    let J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime → E) (t : ℝ) :=
      spatialConvolution κ (fun x => F (t,x))
    let Pδ (t : ℝ) := spatialConvolution κ (fun y => traceExtension hT P t y)
    let Qδ (t : ℝ) := gradient (spatialConvolution κ (fun y => traceExtension hT Ψ t y))
    let Aδ (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (Qδ t x) (Pδ t x)
    let Bδ (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (Qδ t x) (Pδ t x)
    (∀ᵐ t ∂timeMeasure T, ContDiff ℝ 1 (fun x => c (t,x)) ∧ (∀ x, c (t,x) ≠ 0) ∧
      ContDiff ℝ 1 (fun x => v (t,x))) →
    (∀ᵐ t ∂timeMeasure T, LocallyIntegrable (fun x => p (t,x)) volume ∧
      LocallyIntegrable (fun x => q (t,x)) volume ∧ LocallyIntegrable (fun x => A (t,x)) volume ∧
      LocallyIntegrable (fun x => B (t,x)) volume) →
    (∀ᵐ t ∂timeMeasure T, LocallyIntegrable (fun x => f (t,x)) volume ∧
      LocallyIntegrable (fun x => g (t,x)) volume ∧ LocallyIntegrable (fun x => G (t,x)) volume ∧
      LocallyIntegrable (fun x => H (t,x)) volume) →
    ∀ᵐ t ∂timeMeasure T,
      (∀ x, divergence (J A t) x + J (G+H) t x - divergence (Aδ t) x =
        (J G t x + divergence (J A t - Aδ t) x) + J H t x) ∧
      (∀ x, J (B+(f+g)) t x - Bδ t x = (J f t x + (J B t x - Bδ t x)) + J g t x) := by
  intro p q A B J Pδ Qδ Aδ Bδ hCoeff hData hSrc
  filter_upwards [hU.spatialConvolution_cutoffTrace_eq hT P Ψ κ hχ hP hΨ,hCoeff,hData,hSrc] with t ht hc hd hf
  obtain ⟨hp,_,hq⟩ := ht
  obtain ⟨hct,hn,hvt⟩ := hc
  obtain ⟨hpt,hqt,hAt,hBt⟩ := hd
  obtain ⟨hft,hgt,hGt,hHt⟩ := hf
  change Pδ t = J p t at hp
  change Qδ t = J q t at hq
  have hExact := spatialConvolution_acoustic_flux_split κ hct hn hvt hpt hqt hft hgt hGt hHt hAt hBt
  have heA : Aδ t = fun x => vectorFlux (c (t,x)) (v (t,x)) (J q t x) (J p t x) := by
    funext x
    dsimp only [Aδ]
    rw [hp,hq]
  have heB : Bδ t = fun x => scalarFlux (c (t,x)) (v (t,x)) (J q t x) (J p t x) := by
    funext x
    dsimp only [Bδ]
    rw [hp,hq]
  have hpEq (x : Space) : divergence (J A t) x + J (G+H) t x =
      divergence (Aδ t) x + (J G t x + divergence (J A t-Aδ t) x) + J H t x := by
    rw [heA]
    exact hExact.1 x
  have hψEq (x : Space) : J (B+(f+g)) t x =
      Bδ t x + (J f t x + (J B t x-Bδ t x)) + J g t x := by
    rw [heB]
    exact congrFun hExact.2 x
  constructor
  · intro x
    rw [hpEq x]
    ring
  · intro x
    rw [hψEq x]
    ring

end ChaplyginBlowup.Acoustic
