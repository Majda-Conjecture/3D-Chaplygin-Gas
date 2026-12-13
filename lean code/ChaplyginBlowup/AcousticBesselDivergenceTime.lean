import ChaplyginBlowup.AcousticBesselTime
import ChaplyginBlowup.AcousticBesselWeakCommutator

/-! A continuous Fourier trace for the regularized weak divergence.
This is the actual second term of the two-source Jacobi feedback. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv FourierTransform

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

private theorem weightedTransform_add {s : ℝ} {f₁ f₂ g₁ g₂ : SpatialL2}
    (h₁ : IsWeightedTransform s f₁ g₁) (h₂ : IsWeightedTransform s f₂ g₂) :
    IsWeightedTransform s (f₁+f₂) (g₁+g₂) := by
  have hF : 𝓕 (f₁+f₂) = 𝓕 f₁+𝓕 f₂ := (fourierCLM ℂ SpatialL2).map_add _ _
  rw [IsWeightedTransform,hF]
  filter_upwards [h₁,h₂,Lp.coeFn_add g₁ g₂,Lp.coeFn_add (𝓕 f₁) (𝓕 f₂)] with x hx hy hf hg
  rw [hf,hg]
  change g₁ x+g₂ x = weight s x • ((𝓕 f₁) x+(𝓕 f₂) x)
  rw [hx,hy,smul_add]

def besselDivergenceL2 (q : Fin 3 → SpatialL2) : SpatialL2 :=
  ∑ i, besselGradientL2 i (q i)

theorem besselDivergenceL2_as_distribution (q : Fin 3 → SpatialL2) :
    ((besselDivergenceL2 q : SpatialL2) : Dist) =
      physicalBesselDist (∑ i : Fin 3, ∂_{axis i} (q i : Dist)) := by
  let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
  change L (∑ i : Fin 3, besselGradientL2 i (q i)) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physicalBesselDist_lineDeriv_comm,physicalBesselGradientDist_of_L2]
  rfl

theorem besselDivergenceL2_continuousTrace_gain {I : Set ℝ} {s : ℝ}
    {q Q : Fin 3 → ℝ → SpatialL2}
    (hQ : ∀ i, ContinuousOn (Q i) I)
    (h : ∀ i t, t ∈ I → IsWeightedTransform s (q i t) (Q i t)) :
    ∃ G : ℝ → SpatialL2, ContinuousOn G I ∧
      ∀ t ∈ I, IsWeightedTransform (s+1) (besselDivergenceL2 (fun i => q i t)) (G t) ∧
        ‖G t‖ ≤ ∑ i, ‖Q i t‖ := by
  choose g hg hG using fun i => besselGradientL2_continuousTrace_gain i (hQ i) (h i)
  refine ⟨fun t => ∑ i, g i t,continuousOn_finsetSum _ (fun i _ => hg i),?_⟩
  intro t ht
  refine ⟨?_,(norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hG i t ht).2)⟩
  have he (i : Fin 3) := (hG i t ht).1
  simpa only [besselDivergenceL2,Fin.sum_univ_three] using
    weightedTransform_add (weightedTransform_add (he 0) (he 1)) (he 2)

end ChaplyginBlowup.Sobolev
