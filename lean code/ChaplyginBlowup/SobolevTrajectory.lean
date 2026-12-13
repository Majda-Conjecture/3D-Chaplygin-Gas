import ChaplyginBlowup.Equation
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sobolev regularity in space and time in Theorem 1.1, expressed using the Fourier transform on L². -/
noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

abbrev SpatialL2 := Lp ℂ 2 (volume : Measure Space)

/-- Rescaling the frequency by 2π in the Sobolev weight accounts for Mathlib's Fourier phase. -/
def weight (s : ℝ) (ξ : Space) : ℝ :=
  (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (s / 2)

/-- The function g represents the weighted Fourier transform of f in the Hˢ norm. -/
def IsWeightedTransform (s : ℝ) (f g : SpatialL2) : Prop :=
  (⇑g) =ᵐ[volume] fun ξ => weight s ξ • (𝓕 f) ξ

/-- The same function is continuous in time with values in Hˢ and continuously differentiable in time with values in Hˢ⁻¹. -/
def TimeRegularityOn (s : ℝ) (I : Set ℝ) (f : ℝ → Space → ℝ) : Prop :=
  ∃ physical high low : ℝ → SpatialL2,
    ContinuousOn high I ∧ ContDiffOn ℝ 1 low I ∧
      ∀ t ∈ I, (⇑(physical t)) =ᵐ[volume] (fun x => (f t x : ℂ)) ∧
        IsWeightedTransform s (physical t) (high t) ∧
        IsWeightedTransform (s - 1) (physical t) (low t)

end ChaplyginBlowup.Sobolev
