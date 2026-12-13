import ChaplyginBlowup.TransverseZeroTraceFromPhysicalFrames
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData

/-! The constructed transverse solution vanishes at every label outside
the support of the physical inputs. The same solution can be extended by
zero and transported to physical coordinates. -/

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 15700000 in
theorem transverseFullTrace_eq_zero_off_support {T C Kf L : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    {O K : Set D} (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F) (a : D → E) (W : D → Trace T E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
      (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
        (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ y, ⟪H x t y,y⟫ ≤ C*‖y‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q x t y‖)
    (hZero : ∀ x ∈ O, x ∉ K → f x = 0 ∧ a x = 0)
    (hMean : ∀ x ∈ O, 0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x)
    (hInit : ∀ x ∈ O, (s:ℝ) = 0 → W x s = a x)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
        ((-(2:ℝ) • P.comp (Q₁ x t)) (W x t)+P (f x t)) (Icc 0 T) (t:ℝ)) :
    ∀ x ∈ O, x ∉ K → W x = 0 ∧ traceClmApply T (Q x) (W x) = 0 := by
  obtain ⟨A,g,_,_,hData⟩ := exists_transverseHistory_normalizedTraceData hKf Q Q₁ f hQ hQ₁ hf hFiber
  intro x hx hxK
  obtain ⟨hF,hA⟩ := hZero x hx hxK
  have hCoeff (t : Icc (0:ℝ) T) := (hData x hx).2.2 t
  have hWRate (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
      (A x t (W x t)) (Icc 0 T) (t:ℝ) := by
    rw [(hCoeff t).1]
    simpa only [hF,ContinuousMap.zero_apply,map_zero,add_zero] using hRate x hx t
  have hW : W x = 0 := transverseTrace_eq_zero_of_frameTraces s hC hKf hL hGap
    (Q x) (Q₁ x) (V x) (H x) (A x) (W x) (hFrame x hx) (hD x hx) (hD₁ x hx) (hV x hx) (hH x hx)
    (fun t _ => hFiber x hx t) (fun t _ => (hCoeff t).1)
    (by simpa only [hA,smul_zero] using hMean x hx) (by simpa only [hA] using hInit x hx) hWRate
  exact ⟨hW,by rw [hW,map_zero]⟩

end ChaplyginBlowup.Ray
