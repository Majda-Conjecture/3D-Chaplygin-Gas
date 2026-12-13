import ChaplyginBlowup.ConjugatingWeightReciprocalTrace
import ChaplyginBlowup.FixedSpatialMultiplierTraceTime

/-! The actual reciprocal weight in the quadratic forcing is static,
so it multiplies both the source and its time derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 11000000 in
theorem conjugatingWeightReciprocalTrace_hasDerivWithinAt {T a R : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U U₁ V V₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hU₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hV₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t))
    (hV₀ : ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => (conjugatingWeight a R x)⁻¹ • U [] t x)
    (hV₁₀ : ∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] fun x => (conjugatingWeight a R x)⁻¹ • U₁ [] t x)
    (hUt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U w)) (U₁ w t) (Icc 0 T) t) :
    ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (V w)) (V₁ w t) (Icc 0 T) t := by
  let f (x : Space) := (conjugatingWeight a R x)⁻¹
  let L : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ AcousticFibre)
  let C := L ∘ f
  have hf : ContDiff ℝ ∞ f := (conjugatingWeight_contDiff a R).inv
    (fun x => (conjugatingWeight_pos a R x).ne')
  have hC : ContDiff ℝ ∞ C := L.contDiff.comp hf
  have hCB (w : List Space) : ∃ B : ℝ, ∀ x, ‖orderedDerivative w C x‖ ≤ B := by
    obtain ⟨b,hb⟩ := conjugatingWeight_reciprocal_ordered_spatiallyBounded ha ha' hR w
    refine ⟨‖L‖*b,fun x => ?_⟩
    rw [orderedDerivative_map isOpen_univ w L hf.contDiffOn (mem_univ x)]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  exact fixedSpatialMultiplierTrace_hasDerivWithinAt hT C hC hCB U U₁ V V₁
    hU hU₁ hV hV₁ hV₀ hV₁₀ hUt

end ChaplyginBlowup.Acoustic
