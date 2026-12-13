import ChaplyginBlowup.TransverseFullTraceOfFrameTraces
import ChaplyginBlowup.LinearEvolutionSmoothParameterTrace

/-! Solve the closed history and continuation for the forced part of the
transverse profile, with zero prescribed historical mean or initial value. -/

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 10500000 in
theorem exists_transverse_zeroPrescribedTrace_of_frameTraces
    {T C Kf L : ℝ} (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F)) (f : D → Trace T F)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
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
    ∃ W : D → Trace T E, ContDiffOn ℝ ∞ W O ∧
      ∀ x ∈ O,
        (0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧
        ((s:ℝ) = 0 → W x s = 0) ∧
        ∀ t : Icc (0:ℝ) T, let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
          HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
            ((-(2:ℝ) • P.comp (Q₁ x t)) (W x t)+P (f x t)) (Icc 0 T) (t:ℝ) := by
  let a : D → E := fun _ => 0
  obtain ⟨B,g,U,i,W,hB,hg,hi,hSolved⟩ := exists_transverse_fullTrace_of_frameTraces s hC hKf hL hGap hO
    Q Q₁ V H f a hQ hQ₁ hf contDiffOn_const hFrame hD hD₁ hV hH hFiber
  have hW : ContDiffOn ℝ ∞ W O := Evolution.contDiffOn_of_anchoredForcedTrace hO s B i g W hB hi hg U
    (fun x hx => (hSolved x hx).2.2.2.1) (fun x hx => (hSolved x hx).2.2.2.2.1)
  refine ⟨W,hW,fun x hx => ⟨?_,(hSolved x hx).2.2.1,?_⟩⟩
  · intro hs
    simpa only [a,smul_zero] using (hSolved x hx).2.1 hs
  · intro t
    obtain ⟨hBt,hgt⟩ := (hSolved x hx).1.2.2 t
    simpa only [hBt,hgt] using (hSolved x hx).2.2.2.2.1 t

end ChaplyginBlowup.Ray
