import ChaplyginBlowup.SoundConservativeSecondTime
import ChaplyginBlowup.ClosedSpatialTraceWordUniqueness

/-! Different multiplier constructions are identified from their actual
physical representatives before taking the second strong time derivative. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 18000000 in
theorem soundConservativeRateTrace_hasSecondDerivWithinAt_of_physical
    {T : ℝ} (hT : 0 < T)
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
    (hRate : ∀ (w : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U w)) (soundConservativeRateTrace B A w t) (Icc 0 T) t) :
    let V := soundConservativeRateTrace B A
    let B₁ (w : List Space) := F₁ w+(spatialMultiplierTraceProduct (M none) V w+
      spatialMultiplierTraceProduct (M₁ none) U w)
    let A₁ (j : Fin 3) (w : List Space) := spatialMultiplierTraceProduct (M (some j)) V w+
      spatialMultiplierTraceProduct (M₁ (some j)) U w
    (∀ n t, HasSpatialWeakDerivativesTo n (fun w => soundConservativeRateTrace B₁ A₁ w t)) ∧
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w))
      (soundConservativeRateTrace B₁ A₁ w t) (Icc 0 T) t := by
  intro V B₁ A₁
  let P (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M i) U
  have hP₀ (i : Option (Fin 3)) (t : Icc (0:ℝ) T) : P i [] t = M i [] t (U [] t) := by
    simp [P,spatialMultiplierTraceProduct,derivativePartitions]
  have hP (i : Option (Fin 3)) (n : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo n (fun w => P i w t) := by
    obtain ⟨Q,hQ,hQt⟩ := exists_spatialMultiplierTraceProduct (M i) U
      (fun w e _ s _ _ h => hM i w e s h) (hU n)
    have he (w : List Space) : Q w t = P i w t := hQ w t
    simpa only [he] using hQt t
  have hBAll : B = fun w => F w+P none w := by
    apply spatialTraceWords_eq_of_ae_base hT B (fun w => F w+P none w) hB
      (fun n t w e hw => (hF n t w e hw).add (hP none n t w e hw))
    simpa only [traceExtension,ContinuousMap.add_apply,hP₀] using hB₀
  have hAAll : A = fun j => P (some j) := by
    funext j
    apply spatialTraceWords_eq_of_ae_base hT (A j) (P (some j)) (hA j) (hP (some j))
    simpa only [traceExtension,hP₀] using hA₀ j
  have hV (n : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun w => V w t) :=
    hasSpatialWeakDerivativesTo_soundConservativeRateTrace B A t (hB n t) (fun j => hA j (n+1) t)
  exact soundConservativeRateTrace_hasSecondDerivWithinAt hT U F F₁ M M₁ hU hF₁ hFt
    hM hM₁ hMt V hRate hV (by dsimp only [V]; rw [hBAll,hAAll])

end ChaplyginBlowup.Acoustic
