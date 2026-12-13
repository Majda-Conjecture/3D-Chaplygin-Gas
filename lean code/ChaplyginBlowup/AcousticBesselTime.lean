import ChaplyginBlowup.AcousticBesselGain

/-! The same Bessel-regularized field has the stronger time trace.
The estimate is in the physical Fourier norm used in the manuscript. -/

noncomputable section

open Set MeasureTheory Filter FourierTransform
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem weightedTransform_sub {s : ℝ} {f₁ f₂ g₁ g₂ : SpatialL2}
    (h₁ : IsWeightedTransform s f₁ g₁) (h₂ : IsWeightedTransform s f₂ g₂) :
    IsWeightedTransform s (f₁-f₂) (g₁-g₂) := by
  have hF : 𝓕 (f₁-f₂) = 𝓕 f₁-𝓕 f₂ := (fourierCLM ℂ SpatialL2).map_sub _ _
  rw [IsWeightedTransform,hF]
  filter_upwards [h₁,h₂,Lp.coeFn_sub g₁ g₂,Lp.coeFn_sub (𝓕 f₁) (𝓕 f₂)] with x h₁x h₂x hg hf
  rw [hg,hf]
  change g₁ x-g₂ x = weight s x • ((𝓕 f₁) x-(𝓕 f₂) x)
  rw [h₁x,h₂x,smul_sub]

private theorem weightedTransform_unique {s : ℝ} {f g₁ g₂ : SpatialL2}
    (h₁ : IsWeightedTransform s f g₁) (h₂ : IsWeightedTransform s f g₂) : g₁ = g₂ :=
  Lp.ext (h₁.trans h₂.symm)

theorem besselL2_continuousTrace_gain {I : Set ℝ} {s : ℝ} {f g : ℝ → SpatialL2}
    (hg : ContinuousOn g I) (h : ∀ t ∈ I, IsWeightedTransform s (f t) (g t)) :
    ContinuousOn g I ∧ ∀ t ∈ I, IsWeightedTransform (s+2) (besselL2 (f t)) (g t) :=
  ⟨hg,fun t ht => besselL2_gain (h t ht)⟩

theorem besselGradientL2_continuousTrace_gain (i : Fin 3)
    {I : Set ℝ} {s : ℝ} {f g : ℝ → SpatialL2} (hg : ContinuousOn g I)
    (h : ∀ t ∈ I, IsWeightedTransform s (f t) (g t)) :
    ∃ G : ℝ → SpatialL2, ContinuousOn G I ∧ ∀ t ∈ I,
      IsWeightedTransform (s+1) (besselGradientL2 i (f t)) (G t) ∧ ‖G t‖ ≤ ‖g t‖ := by
  classical
  choose z hz hN using fun t ht => besselGradientL2_gain i (h t ht)
  let G (t : ℝ) := if ht : t ∈ I then z t ht else 0
  have hZ (t : ℝ) (ht : t ∈ I) :
      IsWeightedTransform (s+1) (besselGradientL2 i (f t)) (G t) := by
    simpa only [G,dif_pos ht] using hz t ht
  have hD {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) :
      dist (G t) (G u) ≤ dist (g t) (g u) := by
    obtain ⟨a,ha,haN⟩ := besselGradientL2_gain i (weightedTransform_sub (h t ht) (h u hu))
    rw [map_sub] at ha
    have hA := weightedTransform_unique (weightedTransform_sub (hZ t ht) (hZ u hu)) ha
    simpa only [dist_eq_norm,hA] using haN
  refine ⟨G,Metric.continuousOn_iff.mpr ?_,fun t ht => ⟨hZ t ht,?_⟩⟩
  · intro u hu ε hε
    obtain ⟨δ,hδ,hε'⟩ := Metric.continuousOn_iff.mp hg u hu ε hε
    exact ⟨δ,hδ,fun t ht hd => (hD ht hu).trans_lt (hε' t ht hd)⟩
  · simpa only [G,dif_pos ht] using hN t ht

end ChaplyginBlowup.Sobolev
