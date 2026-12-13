import ChaplyginBlowup.LinearEvolutionPrescribedDataUniqueness
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator
import ChaplyginBlowup.TransverseHistoryBoundAtActivation

/-! A label with zero physical forcing and zero prescribed data gives
the zero trace, using the actual frame coercivity on its history. -/

noncomputable section

open Set
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 12500000 in
theorem transverseTrace_eq_zero_of_frameTraces {T C Kf L : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F)) (A : Trace T (E →L[ℝ] E))
    (W : Trace T E)
    (hFrame : ∀ t : Icc (0:ℝ) T, t ≤ s → Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T, t ≤ s →
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) Q₁)
      (-((traceExtension (s.property.1.trans s.property.2) H t).comp
        (traceExtension (s.property.1.trans s.property.2) Q t))) t)
    (hV : ∀ t : Icc (0:ℝ) T, t ≤ s → ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hA : ∀ t : Icc (0:ℝ) T, t ≤ s →
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hMean : 0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 W)) = 0)
    (hInit : (s:ℝ) = 0 → W s = 0)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) W)
      (A t (W t)) (Icc 0 T) (t:ℝ)) : W = 0 := by
  let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
  let K := 2*Real.sqrt s*(1+‖A‖*(((s:ℝ)/Real.pi)*‖Q‖^2/κ))
  let D := 1+K*(Real.sqrt s*‖A‖)
  obtain ⟨U,_⟩ := Evolution.exists_of_continuousGenerator (s.property.1.trans s.property.2) A
  refine U.forcedTrace_eq_zero_of_zero_prescribedData s (C := D) (K := K) W ?_ hMean hInit hRate
  intro hs
  exact (transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap (norm_nonneg Q) (norm_nonneg A)
    Q Q₁ V H A hFrame hD hD₁ hV hH hFiber le_rfl le_rfl hA).2.2

end ChaplyginBlowup.Ray
