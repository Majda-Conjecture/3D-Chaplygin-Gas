import ChaplyginBlowup.TransverseHistoryTraceCoefficients
import ChaplyginBlowup.TransverseHistoryTraceCoercivity
import ChaplyginBlowup.TransverseHistorySmoothProjection
import ChaplyginBlowup.TransverseHistoryGramTrace
import ChaplyginBlowup.ContinuousTimeTraceInverse
import ChaplyginBlowup.TransverseHistorySmoothReadout

/-! From the actual transported frame and physical force traces, construct
the same zero-displacement history as a smooth family of closed time traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 21000000 in
theorem exists_transverseHistory_smooth_of_frameTraces
    {T C Kf L : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*(T/Real.pi)^2) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    (hFrame : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ t ∈ Ioo 0 T,
      HasDerivAt (traceExtension hT.le (Q x)) (traceExtension hT.le (Q₁ x) t) t)
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le (Q₁ x))
      (-((traceExtension hT.le (H x) t).comp (traceExtension hT.le (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ⟪H x t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖) :
    let κ := (1-C*(T/Real.pi)^2)/(Kf^2*(1+(T/Real.pi)*L)^2)
    let I := timeBackwardIntegral (E := E) hT.le
    let tot := totalTimeIntegral (E := E) hT.le
    ∃ (M : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F))
      (w : D → TimeL2 T E) (W : D → Trace T E),
      (∀ (B : Trace T (E →L[ℝ] F)) (v : TimeL2 T E),
        (M B v : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT.le B t) (v t)) ∧
      ContDiffOn ℝ ∞ w O ∧ ContDiffOn ℝ ∞ W O ∧
        let U (x : D) := M (Q x)
        let U₁ (x : D) := M (Q₁ x)
        let G (x : D) := (U x).adjoint.comp (U x)
        let J (x : D) := (U x).adjoint.comp (U₁ x)-(U₁ x).adjoint.comp (U x)
        let g (x : D) := (U x).adjoint (traceToLp hT.le (f x))
        let A (x : D) := transverseHistoryOperator hT.le (G x) (J x)
        let c (x : D) := T⁻¹ • tot (A x (w x)+I (g x))
        let d (x : D) := g x-J x (w x)
        (∀ x ∈ O, traceToLp hT.le (W x) = w x ∧ tot (w x) = 0 ∧
          (∃ a : E, A x (w x)+I (g x) = timeConstant T a) ∧
          ∀ t : Icc (0:ℝ) T,
            gramOperator (Q x t) (W x t) = c x-tot (d x)+primitiveTrace hT.le (d x) t) ∧
        ∀ x ∈ O, ∀ v : D,
          tot (fderiv ℝ w x v) = 0 ∧
          κ*‖fderiv ℝ w x v‖ ≤ ‖(timeMeanZeroProjection hT.le)
            (((fderiv ℝ A x) v) (w x)+I (fderiv ℝ g x v))‖ := by
  intro κ I tot
  have hPlus : 0 < 1+(T/Real.pi)*L := by
    linarith only [mul_nonneg (div_nonneg hT.le Real.pi_pos.le) hL]
  have hκ : 0 < κ := div_pos hGap (mul_pos (sq_pos_of_pos hKf) (sq_pos_of_pos hPlus))
  obtain ⟨M,_,hM⟩ := exists_timeTraceMultiplier (E := E) (F := F) hT.le
  let U (x : D) := M (Q x)
  let U₁ (x : D) := M (Q₁ x)
  let G (x : D) := (U x).adjoint.comp (U x)
  let J (x : D) := (U x).adjoint.comp (U₁ x)-(U₁ x).adjoint.comp (U x)
  let g (x : D) := (U x).adjoint (traceToLp hT.le (f x))
  obtain ⟨hG,hJ,hg,hCoeffs⟩ := transverseHistory_traceCoefficients hT.le M hM Q Q₁ f hQ hQ₁ hf
  have hCo (x : D) (hx : x ∈ O) (u : TimeL2 T E) (hu : tot u = 0) :
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le (G x) (J x) u,u⟫ :=
    transverseHistory_traceCoercivity hT hC hKf hL hGap M hM (Q x) (Q₁ x) (V x) (H x)
      (hFrame x hx) (hD x hx) (hD₁ x hx) (hV x hx) (hH x hx) (hFiber x hx) u hu
  obtain ⟨w,hw,hEq,hDer⟩ := exists_transverseHistory_smoothProjection hT hκ hO G J g hG hJ hg hCo
  obtain ⟨P,hP,hGram⟩ := exists_transverseHistory_gramTrace Q hQ
  have hUnit (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) : IsUnit (P x t) := by
    rw [hGram]
    apply gramOperator_isUnit (Q x t) (inv_pos.mpr hKf)
    intro z
    rw [inv_mul_le_iff₀ hKf]
    exact hFiber x hx t z
  let N (x : D) := Ring.inverse (P x)
  have hN : ContDiffOn ℝ ∞ N O := timeTrace_ringInverse_contDiffOn P hP hUnit
  have hNP (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) (z : E) : N x t (P x t z) = z := by
    change (Ring.inverse (P x)) t (P x t z) = z
    rw [(timeTrace_isUnit_and_inverse_apply (P x) (hUnit x hx)).2 t]
    exact congrArg (fun B : E →L[ℝ] E => B z) (Ring.inverse_mul_cancel _ (hUnit x hx t))
  have hPN (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) (z : E) : P x t (N x t z) = z := by
    change P x t ((Ring.inverse (P x)) t z) = z
    rw [(timeTrace_isUnit_and_inverse_apply (P x) (hUnit x hx)).2 t]
    exact congrArg (fun B : E →L[ℝ] E => B z) (Ring.mul_inverse_cancel _ (hUnit x hx t))
  have hGramAe (x : D) (_hx : x ∈ O) : (G x (w x) : ℝ → E) =ᵐ[timeMeasure T]
      fun t => (traceExtension hT.le (P x) t) (w x t) := by
    filter_upwards [(hCoeffs x).1 (w x)] with t ht
    change G x (w x) t = P x (projIcc 0 T hT.le t) (w x t)
    rw [hGram]
    exact ht
  obtain ⟨W,hW,hR⟩ := exists_transverseHistory_smoothReadout hT G J g w P N hG hJ hg hw hN
    hNP hPN hGramAe (fun x hx => (hEq x hx).2)
  refine ⟨M,w,W,hM,hw,hW,?_,?_⟩
  · intro x hx
    have hEx := hEq x hx
    refine ⟨(hR x hx).1,hEx.1,hEx.2,?_⟩
    intro t
    rw [← hGram x t]
    exact (hR x hx).2 t
  · intro x hx v
    exact ⟨(hDer x hx v).1,(hDer x hx v).2.1⟩

end ChaplyginBlowup.Ray
