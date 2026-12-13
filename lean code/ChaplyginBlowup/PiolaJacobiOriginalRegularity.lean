import ChaplyginBlowup.PiolaJacobiSourceSlices
import ChaplyginBlowup.PiolaProjectedSpatialBound

/-!
Differentiate the same double-endpoint solution tested in the original
two-source variational equation. The coefficients and source are the
actual Piola multipliers in the fixed projected equation. The organization
follows TorusEuler/ProjectedHilbertInverse.lean from the periodic Euler
development, revision fd3a1588967810b9abe42a1dcf46ee662d6434e2.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open Variational TimeSobolev

set_option maxHeartbeats 12500000 in
theorem exists_piolaJacobiDerivatives_of_projectedEquation {T : ℝ} (hT : 0 < T)
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2)
    (n : ℕ) (G D : List Space → SpaceTime → Space →L[ℝ] Space)
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (hGram : ActsAsSlabCoefficient (U.adjoint.comp U) (G []))
    (hDrift : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) (D []))
    (mG : ∀ l : List Space, l.length ≤ n → StronglyMeasurable (G l))
    (mD : ∀ l : List Space, l.length ≤ n → StronglyMeasurable (D l))
    (hReg : ∀ l : List Space, l.length < n → ∀ e : Space,
      ∃ CG CD : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CG (fun a : Space => G l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CD (fun a : Space => D l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          G (e::l) (t,a) = fderiv ℝ (fun x : Space => G l (t,x)) a e) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          D (e::l) (t,a) = fderiv ℝ (fun x : Space => D l (t,x)) a e))
    {C E : SpaceTime → Space →L[ℝ] Space}
    (hC : MemLp C ∞ (labelSlabMeasure T)) (hE : MemLp E ∞ (labelSlabMeasure T))
    (hCRep : ActsAsSlabCoefficient U.adjoint C)
    (hERep : ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) E)
    (C₀ E₀ : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (hC₀ : C₀ [] = spaceFirstSlabMultiplier hC) (hE₀ : E₀ [] = spaceFirstSlabMultiplier hE)
    (hLim : ∀ P ∈ ({C₀,E₀} : Set (List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)),
      ∀ (l : List Space), l.length < n → ∀ (e : Space) (x : spaceFirstL2 T),
        Tendsto (fun k => spatialDifferenceCommutator e (differenceStep k) (P l) x)
          atTop (𝓝 (P (e::l) x)))
    (f₀ f₁ : List Space → spaceFirstL2 T) (hf₀ : HasSpatialWeakDerivativesTo n f₀)
    (hf₁ : HasSpatialWeakDerivativesTo n f₁)
    (hg₀ : f₀ [] = slabSpatialSlices T g₀) (hg₁ : f₁ [] = slabSpatialSlices T g₁)
    {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ*‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hProjection : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
      (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
        (piolaJacobiSource hT.le U J g₀ g₁)) :
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let prod (P : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (f : List Space → spaceFirstL2 T) (l : List Space) :=
        P [] (f l)+spatialWeakCommutator P f l
    let d (l : List Space) := prod C₀ f₁ l+I (prod E₀ f₁ l-prod C₀ f₀ l)
    let A := piolaSpatialOperatorsTo hT.le n hG hD
    let W := slabSpatialPiolaSubspace hT
    ∃ u : List Space → spaceFirstL2 T, u [] = slabSpatialSlices T y ∧
      HasSpatialWeakDerivativesTo n u ∧ ∀ l : List Space, l.length ≤ n →
        let f := d l-spatialWeakCommutator A u l
        u l ∈ W ∧ W.starProjection (A [] (u l)) = W.starProjection f ∧
          κ*‖u l‖ ≤ ‖W.starProjection f‖ ∧
          κ*‖u l‖ ≤ ‖prod C₀ f₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
            (T/Real.pi)*‖prod E₀ f₁ l-prod C₀ f₀ l-
              spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖ := by
  intro I prod d A W
  have ⟨hd₀,hd⟩ := hasSpatialWeakDerivativesTo_piolaJacobiSource hT.le U J hC hE hCRep hERep
    g₀ g₁ n C₀ E₀ hC₀ hE₀ hLim f₀ f₁ hf₀ hf₁ hg₀ hg₁
  obtain ⟨u,hu₀,hu,hU⟩ := exists_piolaJacobiDerivatives hT U J B g₀ g₁ n G D hG hD hGram hDrift
    mG mD hReg hκ hCo hy hProjection d hd hd₀
  refine ⟨u,hu₀,hu,fun l hl => ?_⟩
  obtain ⟨hMem,hEq,hBound⟩ := hU l hl
  exact ⟨hMem,hEq,hBound,piolaProjectedSpatialDerivative_le hT n hG hD u hl
    (prod C₀ f₁ l) (prod E₀ f₁ l-prod C₀ f₀ l) hBound⟩

end ChaplyginBlowup.Acoustic
