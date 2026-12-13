import ChaplyginBlowup.AcousticBesselTimeBounds

/-! Uniform finite bounds for the Bessel gains in the fixed-order
Jacobi formulas, including their same-slice zeroth fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

theorem exists_besselGradient_timeL2_uniformWordBound {T M : ℝ} (n : ℕ) (i : Fin 3)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hM : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselGradientL2 i (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 3*M := by
  obtain ⟨V,hBase,hV,hNorm⟩ := exists_besselGradient_timeL2_wordBound n i U hU
  refine ⟨V,?_,hV,?_⟩
  · rw [hBase]
    exact (besselGradientL2 i).coeFn_compLpL _
  · intro w hw
    exact (hNorm w hw).trans (mul_le_mul (besselGradient_coordinate_bound_le_three i)
      (hM _ (by simp only [List.length_drop]; omega)) (norm_nonneg _) (by norm_num))

theorem exists_bessel_timeL2_uniformWordBound {T M : ℝ} (n : ℕ)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hM : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselL2 (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+2) V ∧
      ∀ w : List (Fin 3), ‖V (w.map axis)‖ ≤ 3*M := by
  obtain ⟨V,hBase,hV,hNorm⟩ := exists_bessel_timeL2_wordBound n U hU
  refine ⟨V,?_,hV,?_⟩
  · rw [hBase]
    exact besselL2.coeFn_compLpL _
  · intro w
    exact (hNorm w).trans (mul_le_mul bessel_coordinate_bound_le_three
      (hM _ (by simp only [List.length_drop]; omega)) (norm_nonneg _) (by norm_num))

end ChaplyginBlowup.Sobolev
