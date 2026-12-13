import ChaplyginBlowup.SoundPhysicalTraceStrongTime
import ChaplyginBlowup.SoundConservativeSecondRateDerivative
import ChaplyginBlowup.SoundRateWeightedProducts

/-! The strong first and second rates from the physical weak balance have
exactly the weighted products used in the spatial derivative estimates. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 32000000 in
theorem exists_soundPhysicalTrace_ratesWithWeightedProducts {T : ℝ} (hT : 0 < T)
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
      fun x => soundPrincipal (axis j) (z (t,x)) (q x))
    (base : AcousticFibre) (g : Space → Space)
    (u₀ f₀ : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu₀ : ∀ t, ContDiff ℝ ∞ (u₀ t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u₀ t)
    (hF₀ : ∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f₀ t)
    (hC₀ : ∀ t x, C (t,x) = weightedSoundConservativeLower (g x) (z (t,x))
      (fderiv ℝ (fun y => (z (t,y)).fst) x) (fderiv ℝ (fun y => (z (t,y)).snd) x)) :
    let P (i : Option (Fin 3)) (V : List Space → Trace T EnergySpace) :=
      spatialMultiplierTraceProduct (M i) V
    let Q (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M₁ i) U
    let J (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      fderiv ℝ (u₀ t) x (axis i)-g x i • u₀ t x
    ∃ V : List Space → Trace T EnergySpace,
      let W (w : List Space) := F₁ w+soundConservativeRateTrace (P none V) (fun j => P (some j) V) w+
        soundConservativeRateTrace (Q none) (fun j => Q (some j)) w
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (W w t) (Icc 0 T) t) ∧
      ∀ t : Icc (0:ℝ) T, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        f₀ t x+∑ i : Fin 3, (soundPrincipal (axis i) base (J i t x)+
          soundPrincipal (axis i) (z (t,x)-base) (J i t x)+
          soundPrincipal (axis i) (u₀ t x) (fderiv ℝ (fun y => z (t,y)-base) x (axis i))) := by
  intro P Q J
  obtain ⟨B,A,hB,hA,hB',hA',hV,hUt⟩ :=
    exists_soundPhysicalTrace_rateFactors hT U F hU hF z u f C hz hC hzW hCW
      hzm hum hfm hCm hu hf hEq M hMC hMA
  obtain ⟨hW,hVt⟩ := soundConservative_secondDerivative_split hT U F F₁ B A M M₁
    hU hF hF₁ hB hA hFt hM hM₁ hMt hB' hA' hUt
  refine ⟨soundConservativeRateTrace B A,hV,hW,hUt,hVt,?_⟩
  have eqBase (L L' : Trace T EnergySpace)
      (h : ∀ᵐ r ∂timeMeasure T, traceExtension hT.le L r = traceExtension hT.le L' r) : L = L' := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [h,traceToLp_ae hT.le L,traceToLp_ae hT.le L'] with r hr hl hl'
    exact hl.trans (hr.trans hl'.symm)
  let MU (i : Option (Fin 3)) : Trace T EnergySpace := (P i U) []
  have hMU (i : Option (Fin 3)) (t : Icc (0:ℝ) T) : MU i t = M i [] t (U [] t) := by
    simp [MU,P,spatialMultiplierTraceProduct,derivativePartitions]
  have hBN : B [] = F []+MU none := by
    apply eqBase
    simpa only [traceExtension,ContinuousMap.add_apply,hMU] using hB'
  have hAC (i : Fin 3) : A i [] = MU (some i) := by
    apply eqBase
    simpa only [traceExtension,hMU] using hA' i
  intro t
  have hBO : (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      f₀ t x+weightedSoundConservativeLower (g x) (z (t,x))
        (fderiv ℝ (fun y => (z (t,y)).fst) x) (fderiv ℝ (fun y => (z (t,y)).snd) x) (u₀ t x) := by
    rw [hBN,ContinuousMap.add_apply,hMU]
    filter_upwards [Lp.coeFn_add (F [] t) (M none [] t (U [] t)),hMC t (U [] t),hU₀ t,hF₀ t]
      with x hx hMx hUx hFx
    rw [hx]
    change F [] t x + M none [] t (U [] t) x = _
    rw [hMx,hUx,hFx,hC₀]
  have hAO (i : Fin 3) : (A i [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      soundPrincipal (axis i) (z (t,x)) (u₀ t x) := by
    rw [hAC,hMU]
    filter_upwards [hMA i t (U [] t),hU₀ t] with x hx hUx
    rw [hx,hUx]
  have h := soundConservativeRateTrace_base_ae_symmetric t B A (fun x => z (t,x)) (u₀ t) (f₀ t) g
    (hz t) (hu₀ t) (fun i => hA i 1 t) hAO hBO
  filter_upwards [h] with x hx
  exact hx.trans (soundSpatialRate_eq_weightedProducts ((hz t).differentiable (by simp) x)
    (U := u₀ t) (f₀ t x) base (g x))

end ChaplyginBlowup.Acoustic
