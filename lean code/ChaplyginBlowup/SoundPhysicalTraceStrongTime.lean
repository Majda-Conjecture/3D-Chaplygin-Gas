import ChaplyginBlowup.SoundPhysicalTraceFirstTime
import ChaplyginBlowup.SoundConservativeSecondTimePhysical

/-! The actual flux columns, lower terms and force are shared by both
strong time derivatives of a single physical right-inverse field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 25000000 in
/-- Identify the strong first derivative using the actual force and flux traces.
The multiplier identity is first obtained on the original almost-everywhere
representatives used in the weak balance. -/
theorem exists_soundPhysicalTrace_rateFactors {T : ℝ} (hT : 0 < T)
    (U F : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (z u f : SpaceTime → AcousticFibre) (C : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (hz : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => z (t,x)))
    (hC : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => C (t,x)))
    (hzW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => z (t,x)))
    (hCW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => C (t,x)))
    (hzm : AEStronglyMeasurable z ((timeMeasure T).prod (volume : Measure Space)))
    (hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (hfm : AEStronglyMeasurable f ((timeMeasure T).prod (volume : Measure Space)))
    (hCm : AEStronglyMeasurable C ((timeMeasure T).prod (volume : Measure Space)))
    (hu : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre))
    (hf : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre))
    (hEq : ∀ i, WeakBalanceOn (Ioo 0 T) (fun y => soundFibreCoordinate i (u y))
      (fun y => weightedSoundConservativeFluxRow i (z y) (u y))
      (fun y => soundFibreCoordinate i (f y+C y (u y))))
    (M : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hMC : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (M none [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => C (t,x) (q x))
    (hMA : ∀ (j : Fin 3) (t : Icc (0:ℝ) T) (q : EnergySpace), (M (some j) [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis j) (z (t,x)) (q x)) :
    ∃ (B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => B w t)) ∧
      (∀ j n t, HasSpatialWeakDerivativesTo n (fun w => A j w t)) ∧
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
        B [] s = F [] s+M none [] s (U [] s)) ∧
      (∀ j, ∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
        A j [] s = M (some j) [] s (U [] s)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => soundConservativeRateTrace B A w t)) ∧
      ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
        (soundConservativeRateTrace B A w t) (Icc 0 T) t := by
  obtain ⟨B,A,hB,hA,hB₀,hA₀,hV,hUt⟩ :=
    exists_soundPhysicalTrace_strongFirstTime hT U F hU hF z u f C hz hC hzW hCW hzm hum hfm hCm hu hf hEq
  have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hB' : ∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
      B [] s = F [] s+M none [] s (U [] s) := by
    filter_upwards [hI,hB₀,hu,hf] with t hTt hb hu' hf'
    let s := projIcc 0 T hT.le t
    have ht : (s:ℝ) = t := by simp [s,projIcc_of_mem hT.le (show t ∈ Icc (0:ℝ) T from ⟨hTt.1.le,hTt.2⟩)]
    change B [] s = F [] s+M none [] s (U [] s)
    let Q := M none [] s (U [] s)
    apply Lp.ext
    filter_upwards [hb,hu',hf',hMC s (U [] s),Lp.coeFn_add (F [] s) Q] with x hx hu₀ hf₀ hQ hAdd
    change u (t,x) = U [] s x at hu₀
    change f (t,x) = F [] s x at hf₀
    change f (t,x)+C (t,x) (u (t,x)) = B [] s x at hx
    change Q x = C (s,x) (U [] s x) at hQ
    change (F [] s+Q) x = F [] s x+Q x at hAdd
    change B [] s x = (F [] s+Q) x
    rw [hAdd,← hx,← hf₀,hQ,ht,← hu₀]
  have hA' (j : Fin 3) : ∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t;
      A j [] s = M (some j) [] s (U [] s) := by
    filter_upwards [hI,hA₀ j,hu] with t hTt ha hu'
    let s := projIcc 0 T hT.le t
    have ht : (s:ℝ) = t := by simp [s,projIcc_of_mem hT.le (show t ∈ Icc (0:ℝ) T from ⟨hTt.1.le,hTt.2⟩)]
    change A j [] s = M (some j) [] s (U [] s)
    apply Lp.ext
    filter_upwards [ha,hu',hMA j s (U [] s)] with x hx hu₀ hM₀
    change u (t,x) = U [] s x at hu₀
    change soundPrincipal (axis j) (z (t,x)) (u (t,x)) = A j [] s x at hx
    rw [← hx,hM₀,ht,← hu₀]
  exact ⟨B,A,hB,hA,hB',hA',hV,hUt⟩

set_option maxHeartbeats 25000000 in
theorem exists_soundPhysicalTrace_strongTimes {T : ℝ} (hT : 0 < T)
    (U F F₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hF₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t)
    (z u f : SpaceTime → AcousticFibre) (C : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (hz : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => z (t,x)))
    (hC : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => C (t,x)))
    (hzW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => z (t,x)))
    (hCW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => C (t,x)))
    (hzm : AEStronglyMeasurable z ((timeMeasure T).prod (volume : Measure Space)))
    (hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (hfm : AEStronglyMeasurable f ((timeMeasure T).prod (volume : Measure Space)))
    (hCm : AEStronglyMeasurable C ((timeMeasure T).prod (volume : Measure Space)))
    (hu : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre))
    (hf : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre))
    (hEq : ∀ i, WeakBalanceOn (Ioo 0 T) (fun y => soundFibreCoordinate i (u y))
      (fun y => weightedSoundConservativeFluxRow i (z y) (u y))
      (fun y => soundFibreCoordinate i (f y+C y (u y))))
    (M M₁ : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hM : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M i w t u) (M i w t v+M i (e::w) t u))
    (hM₁ : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M₁ i w t u) (M₁ i w t v+M₁ i (e::w) t u))
    (hMt : ∀ i w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (M i w)) (M₁ i w t) (Icc 0 T) t)
    (hMC : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (M none [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => C (t,x) (q x))
    (hMA : ∀ (j : Fin 3) (t : Icc (0:ℝ) T) (q : EnergySpace), (M (some j) [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis j) (z (t,x)) (q x)) :
    ∃ V W : List Space → Trace T EnergySpace,
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t) ∧
      ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (W w t) (Icc 0 T) t := by
  obtain ⟨B,A,hB,hA,hB',hA',hV,hUt⟩ :=
    exists_soundPhysicalTrace_rateFactors hT U F hU hF z u f C hz hC hzW hCW
      hzm hum hfm hCm hu hf hEq M hMC hMA
  let V := soundConservativeRateTrace B A
  have hVt := soundConservativeRateTrace_hasSecondDerivWithinAt_of_physical hT U F F₁ B A M M₁
    hU hF hF₁ hB hA hFt hM hM₁ hMt hB' hA' hUt
  exact ⟨V,_,hV,hVt.1,hUt,hVt.2⟩

end ChaplyginBlowup.Acoustic
