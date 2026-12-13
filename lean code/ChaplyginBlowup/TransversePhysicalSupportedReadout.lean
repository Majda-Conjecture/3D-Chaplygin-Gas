import ChaplyginBlowup.TransverseSupportedFullTrace
import ChaplyginBlowup.TransverseNormalizedForcedPath
import ChaplyginBlowup.GramInverseFrameBound

/-! Read the supported physical amplitude from the very same normalized
solution, preserving the force, tangent plane, and closed-time equation. -/

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 16000000 in
theorem transversePhysical_supportedReadout_of_prescribedTrace {T C Kf L : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    {O K : Set D} (Q Q₁ : D → Trace T (E →L[ℝ] Space)) (V H : D → Trace T (Space →L[ℝ] Space))
    (m f : D → Trace T Space) (a : D → E) (W : D → Trace T E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hFrame : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
      (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
        (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ y, ⟪H x t y,y⟫ ≤ C*‖y‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q x t y‖)
    (hm : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, m x t ≠ 0)
    (hRange : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, range (Q x t) = {y : Space | ⟪m x t,y⟫ = 0})
    (hPerp : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, ⟪m x t,f x t⟫ = 0)
    (hZero : ∀ x ∈ O, x ∉ K → f x = 0 ∧ a x = 0)
    (hMean : ∀ x ∈ O, 0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x)
    (hInit : ∀ x ∈ O, (s:ℝ) = 0 → W x s = a x)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
        ((-(2:ℝ) • P.comp (Q₁ x t)) (W x t)+P (f x t)) (Icc 0 T) (t:ℝ)) :
    let U (x : D) := traceClmApply T (Q x) (W x)
    ContDiffOn ℝ ∞ U O ∧ (∀ x ∈ O, x ∉ K → U x = 0) ∧
      ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, ⟪m x t,U x t⟫ = 0 ∧
        HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (U x))
          (amplitudeRhs (V x t) (m x t) (U x t)+f x t) (Icc 0 T) (t:ℝ) := by
  intro U
  have hSupp := transverseFullTrace_eq_zero_off_support s hC hKf hL hGap Q Q₁ V H f a W hQ hQ₁ hf
    (fun x hx t _ => hFrame x hx t) (fun x hx t _ => hD x hx t) hD₁ hV hH hFiber hZero hMean hInit hRate
  refine ⟨contDiffOn_traceClmApply hQ hW,fun x hx hxK => (hSupp x hx hxK).2,?_⟩
  intro x hx t
  have hGram := (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q x t) hKf (hFiber x hx t)).1
  exact transversePhysicalTrace_hasDerivWithinAt_of_normalizedRate (s.property.1.trans s.property.2)
    (Q x) (Q₁ x) (V x) (m x) (f x) (W x) t (hD x hx t) (hFrame x hx t) (hm x hx t) (hRange x hx t)
    (hPerp x hx t) hGram (hRate x hx t)

end ChaplyginBlowup.Ray
