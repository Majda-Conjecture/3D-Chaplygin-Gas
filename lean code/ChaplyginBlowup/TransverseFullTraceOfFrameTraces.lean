import ChaplyginBlowup.TransverseHistoryActivationDatum
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator
import ChaplyginBlowup.LinearEvolutionPrescribedHistoryContinuation

/-! Select one normalized trajectory on the whole physical time interval.
Its prescribed history and its Duhamel formula share the same source,
transported frame and activation datum. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Interval
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 18000000 in
theorem exists_transverse_fullTrace_of_frameTraces
    {T C Kf L : ℝ} (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F) (a : D → E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hf : ContDiffOn ℝ ∞ f O) (ha : ContDiffOn ℝ ∞ a O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ),
      HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
        (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
          (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H x t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖) :
    let hT := s.property.1.trans s.property.2
    ∃ (B : D → Trace T (E →L[ℝ] E)) (g : D → Trace T E)
      (U : ∀ x : D, Evolution T hT (B x)) (i : D → E) (W : D → Trace T E),
      ContDiffOn ℝ ∞ B O ∧ ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ i O ∧
      ∀ x ∈ O,
        (‖B x‖ ≤ 2*Kf*‖Q₁ x‖ ∧ ‖g x‖ ≤ Kf*‖f x‖ ∧ ∀ t : Icc (0:ℝ) T,
          let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
          B x t = -(2:ℝ) • P.comp (Q₁ x t) ∧ g x t = P (f x t)) ∧
        (0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x) ∧
        ((s:ℝ) = 0 → W x s = a x) ∧ (W x s = i x) ∧
        (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W x))
          (B x t (W x t)+g x t) (Icc 0 T) (t:ℝ)) ∧
        ∀ t : Icc (0:ℝ) T, W x t = (U x).propagator t s (i x)+
          ∫ r in (s:ℝ)..(t:ℝ), (U x).forward t ((U x).transformedForcing (g x) r) := by
  classical
  intro hT
  obtain ⟨B,g,hB,hg,hData⟩ := exists_transverseHistory_normalizedTraceData hKf Q Q₁ f hQ hQ₁ hf hFiber
  obtain ⟨i,hi,hiZero,hHist⟩ := exists_transverse_activationDatum_of_frameTraces
    s hC hKf hL hGap hO Q Q₁ V H f a B g hQ hQ₁ hf ha hFrame hD hD₁ hV hH
    (fun x hx t _ => hFiber x hx t) (fun x hx => (hData x hx).2.2)
  choose U _hU using fun x : D => Evolution.exists_of_continuousGenerator hT (B x)
  choose W hW using fun x : D => (U x).exists_solution_with_value_at (g x) s (i x)
  refine ⟨B,g,U,i,W,hB,hg,hi,fun x hx => ⟨hData x hx,?_,?_,(hW x).1,(hW x).2.1,(hW x).2.2⟩⟩
  · intro hs
    obtain ⟨hist,_,hHistData⟩ := hHist hs
    obtain ⟨hEnd,hAverage,hRate⟩ := hHistData x hx
    obtain ⟨W₀,hRestrict,hInit,hRate₀,_⟩ :=
      (U x).exists_forcedTrace_with_restrictedHistory s (g x) (hist x) hRate
    have hMatch : W x = W₀ := (U x).forcedTrace_eq_of_value (g x) (W x) W₀ s
      ((hW x).1.trans (hEnd.trans hInit.symm)) (hW x).2.1 hRate₀
    rw [hMatch,hRestrict]
    exact hAverage
  · intro hs
    rw [(hW x).1, hiZero hs]

end ChaplyginBlowup.Ray
