import ChaplyginBlowup.SoundConservativeSecondTimePhysical
import ChaplyginBlowup.SoundConservativeSecondRateSplit

/-! The second strong time derivative of the same solution is the time
derivative of the original source plus the two actual spatial rates. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16000000 in
theorem soundConservative_secondDerivative_split {T : ℝ} (hT : 0 < T)
    (U F F₁ B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (M M₁ : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hF : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => F w t))
    (hF₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => F₁ w t))
    (hB : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => B w t))
    (hA : ∀ j n t, HasSpatialWeakDerivativesTo n (fun w => A j w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t)
    (hM : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M i w t u) (M i w t v+M i (e::w) t u))
    (hM₁ : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M₁ i w t u) (M₁ i w t v+M₁ i (e::w) t u))
    (hMt : ∀ i w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (M i w)) (M₁ i w t) (Icc 0 T) t)
    (hB₀ : ∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
      B [] s = F [] s+M none [] s (U [] s))
    (hA₀ : ∀ j, ∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
      A j [] s = M (some j) [] s (U [] s))
    (hRate : ∀ w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U w)) (soundConservativeRateTrace B A w t)
        (Icc 0 T) t) :
    let V := soundConservativeRateTrace B A
    let P (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M i) V
    let Q (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M₁ i) U
    let W (w : List Space) := F₁ w+soundConservativeRateTrace (P none) (fun j => P (some j)) w+
      soundConservativeRateTrace (Q none) (fun j => Q (some j)) w
    (∀ n t, HasSpatialWeakDerivativesTo n (fun w => W w t)) ∧
    ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (W w t) (Icc 0 T) t := by
  intro V P Q W
  have h := soundConservativeRateTrace_hasSecondDerivWithinAt_of_physical hT U F F₁ B A
    M M₁ hU hF hF₁ hB hA hFt hM hM₁ hMt hB₀ hA₀ hRate
  change (∀ n t, HasSpatialWeakDerivativesTo n (fun w =>
    soundConservativeRateTrace (fun l => F₁ l+(P none l+Q none l))
      (fun j l => P (some j) l+Q (some j) l) w t)) ∧
    (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w))
      (soundConservativeRateTrace (fun l => F₁ l+(P none l+Q none l))
        (fun j l => P (some j) l+Q (some j) l) w t) (Icc 0 T) t) at h
  simpa only [soundConservativeRateTrace_add_source_twoProducts,W] using h

end ChaplyginBlowup.Acoustic
