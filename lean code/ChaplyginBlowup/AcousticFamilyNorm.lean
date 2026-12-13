import ChaplyginBlowup.RadialEnvelope

/-! Combining the derivatives in ℓ² at a fixed time or on a fixed annulus gives bounds independent of the number of components. -/
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

/-- The exact square-sum identity can be used with spatial volume or with the
restriction to a single spacetime annulus, before taking the supremum over annuli. -/
theorem eLpNorm_sq_sum_components {X A : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset A)
    (u : A → X → ℝ) (hu : ∀ a ∈ s, AEStronglyMeasurable (u a) μ) :
    (eLpNorm (fun x => Real.sqrt (∑ a ∈ s, (u a x)^2)) 2 μ)^2 =
      ∑ a ∈ s, (eLpNorm (u a) 2 μ)^2 := by
  have hterm (a : A) (x : X) : ENNReal.ofReal ((u a x)^2) = ‖u a x‖ₑ^2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp_rw [l2_square_integral]
  calc
    _ = ∫⁻ x, ∑ a ∈ s, ‖u a x‖ₑ^2 ∂μ := by
      apply lintegral_congr
      intro x
      have hh : 0 ≤ ∑ a ∈ s, (u a x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hh,
        ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (u a x))]
      simp_rw [hterm]
    _ = _ := lintegral_finsetSum' s (fun a ha => (hu a ha).enorm.pow_const (2:ℕ))

end ChaplyginBlowup.Acoustic
