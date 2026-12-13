import ChaplyginBlowup.TransverseEvolutionFromFrameTraces
import ChaplyginBlowup.LinearEvolutionPrescribedDataUniqueness
import ChaplyginBlowup.TransverseHistoryBoundAtActivation

/-! The quantitative history/forward construction and the physical
closed-label readout refer to the same normalized forced trace. -/

noncomputable section

open Set
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 6500000 in
theorem transverseTrace_eq_of_same_frame_force {T C Kf L : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F))
    (f : Trace T F) (a : E) (W₁ W₂ : Trace T E)
    (hFrame : ∀ t : Icc (0:ℝ) T, t ≤ s → Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T, t ≤ s →
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) Q₁)
      (-((traceExtension (s.property.1.trans s.property.2) H t).comp
        (traceExtension (s.property.1.trans s.property.2) Q t))) t)
    (hV : ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ x, ⟪H t x,x⟫ ≤ C*‖x‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T) x, ‖x‖ ≤ Kf*‖Q t x‖) :
    let Prescribed (W : Trace T E) :=
      (0 < (s:ℝ) → totalTimeIntegral s.property.1
        (traceToLp s.property.1 (restrictTrace s.property.2 W)) = (s:ℝ) • a) ∧
      ((s:ℝ) = 0 → W s = a) ∧
      ∀ t : Icc (0:ℝ) T, let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
        HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) W)
          ((-(2:ℝ) • P.comp (Q₁ t)) (W t)+P (f t)) (Icc 0 T) (t:ℝ)
    Prescribed W₁ → Prescribed W₂ → W₁ = W₂ := by
  intro Prescribed h₁ h₂
  let hT := s.property.1.trans s.property.2
  obtain ⟨B,g,U,_,_,_,hRead⟩ := exists_transverseEvolution_of_frameTraces hT hKf Q Q₁ f hFiber
  let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
  let K := 2*Real.sqrt s*(1+‖B‖*(((s:ℝ)/Real.pi)*‖Q‖^2/κ))
  let D := 1+K*(Real.sqrt s*‖B‖)
  have hHistory (hs : 0 < (s:ℝ)) := (transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap
    (norm_nonneg Q) (norm_nonneg B) Q Q₁ V H B hFrame hD hD₁ hV hH (fun t _ => hFiber t) le_rfl le_rfl
    (fun t _ => (hRead t).1)).2.2
  have hRate (W : Trace T E) (hW : Prescribed W) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT W) (B t (W t)+g t) (Icc 0 T) (t:ℝ) := by
    rw [(hRead t).1,(hRead t).2]
    exact hW.2.2 t
  exact U.forcedTrace_eq_of_prescribedData s (C := D) (K := K) g W₁ W₂ a hHistory
    h₁.1 h₂.1 h₁.2.1 h₂.2.1 (hRate W₁ h₁) (hRate W₂ h₂)

end ChaplyginBlowup.Ray
