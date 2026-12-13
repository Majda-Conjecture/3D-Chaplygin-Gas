import ChaplyginBlowup.SoundConservativeStrongTime
import ChaplyginBlowup.SpatialMultiplierTraceProductTimeDerivative

/-! The twice differentiated correction uses the same force, fluxes and
solution. Both Leibniz terms remain in each differentiated product. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 20000000 in
/-- Once the actual conservative coefficients and exterior forcing have one
strong time derivative, derive the two time derivatives of the same weak
solution. All output traces retain their spatial weak derivatives. -/
theorem soundConservativeRateTrace_hasSecondDerivWithinAt {T : ℝ} (hT : 0 < T)
    (U F F₁ : List Space → Trace T EnergySpace)
    (M M₁ : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hF₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => F₁ w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t)
    (hM : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M i w t u) (M i w t v+M i (e::w) t u))
    (hM₁ : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M₁ i w t u) (M₁ i w t v+M₁ i (e::w) t u))
    (hMt : ∀ i w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (M i w)) (M₁ i w t) (Icc 0 T) t)
    (rate : List Space → Trace T EnergySpace)
    (hRate : ∀ (w : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U w)) (rate w t) (Icc 0 T) t)
    (hRateSpatial : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => rate w t)) :
    let B (w : List Space) := F w+spatialMultiplierTraceProduct (M none) U w
    let A (j : Fin 3) := spatialMultiplierTraceProduct (M (some j)) U
    let B₁ (w : List Space) := F₁ w+(spatialMultiplierTraceProduct (M none) rate w+
      spatialMultiplierTraceProduct (M₁ none) U w)
    let A₁ (j : Fin 3) (w : List Space) := spatialMultiplierTraceProduct (M (some j)) rate w+
      spatialMultiplierTraceProduct (M₁ (some j)) U w
    rate = soundConservativeRateTrace B A →
    (∀ n t, HasSpatialWeakDerivativesTo n (fun w => soundConservativeRateTrace B₁ A₁ w t)) ∧
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (rate w))
      (soundConservativeRateTrace B₁ A₁ w t) (Icc 0 T) t := by
  intro B A B₁ A₁ he
  have hProduct (P : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
      (V : List Space → Trace T EnergySpace)
      (hP : ∀ w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (P w t u) (P w t v+P (e::w) t u))
      (hV : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => V w t)) (n : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo n (fun w => spatialMultiplierTraceProduct P V w t) := by
    obtain ⟨Q,hQ,hD⟩ := exists_spatialMultiplierTraceProduct P V
      (fun w e _ s _ _ h => hP w e s h) (hV n)
    have hSame (w : List Space) : spatialMultiplierTraceProduct P V w t = Q w t := (hQ w t).symm
    simpa only [hSame] using hD t
  have hBs (n : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun w => B₁ w t) :=
    fun w e hw => (hF₁ n t w e hw).add ((hProduct _ _ (hM none) hRateSpatial n t w e hw).add
      (hProduct _ _ (hM₁ none) hU n t w e hw))
  have hAs (j : Fin 3) (n : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo n (fun w => A₁ j w t) :=
    fun w e hw => (hProduct _ _ (hM (some j)) hRateSpatial n t w e hw).add
      (hProduct _ _ (hM₁ (some j)) hU n t w e hw)
  have hP (i : Option (Fin 3)) (w : List Space) (t : Icc (0:ℝ) T) :=
    spatialMultiplierTraceProduct_hasDerivWithinAt hT.le (M i) (M₁ i) U rate w t
      (fun j _ => hMt i j t) (fun j _ => hRate j t)
  refine ⟨fun n t => hasSpatialWeakDerivativesTo_soundConservativeRateTrace B₁ A₁ t
    (hBs n t) (fun j => hAs j (n+1) t),?_⟩
  intro w t
  have hBt : HasDerivWithinAt (traceExtension hT.le (B w)) (B₁ w t) (Icc 0 T) t :=
    (hFt w t).add (hP none w t)
  have hAt : HasDerivWithinAt (fun s => ∑ j : Fin 3, traceExtension hT.le (A j (axis j::w)) s)
      (∑ j : Fin 3, A₁ j (axis j::w) t) (Icc 0 T) t := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact hP (some j) (axis j::w) t
  have hEquation (s : ℝ) : traceExtension hT.le (rate w) s =
      traceExtension hT.le (B w) s+∑ j : Fin 3, traceExtension hT.le (A j (axis j::w)) s := by
    simp only [he,traceExtension,soundConservativeRateTrace,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  rw [funext hEquation]
  simpa only [soundConservativeRateTrace,ContinuousMap.add_apply,ContinuousMap.sum_apply,Pi.add_def]
    using hBt.add hAt

end ChaplyginBlowup.Acoustic
