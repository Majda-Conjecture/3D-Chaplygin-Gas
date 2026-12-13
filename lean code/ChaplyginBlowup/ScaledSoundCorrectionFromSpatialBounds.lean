import ChaplyginBlowup.SoundPhysicalRatesWeightedProducts
import ChaplyginBlowup.PhysicalWeightedTimeRatesTame
import ChaplyginBlowup.SoundSpatialTimeTameCombination
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalBudget
import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity

/-! The actual weighted weak solution enters the scaled correction space.
Its spatial estimates at high and low order control the full correction. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 42000000 in
theorem exists_scaledSoundCorrection_of_physicalSpatialBounds :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ {T a R freq : ℝ} (hT : 0 < T) (_hR : 1 ≤ R) (_ha : |a| ≤ (3:ℝ)/2) (hFreq : 1 ≤ freq)
      {b j : ℕ}, 3 ≤ b → b+2 ≤ j →
    ∀ (U F F₁ : List Space → Trace T EnergySpace),
    ∀ (_hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (_hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (_hF₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t))
    (_hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t)
    (z u f : SpaceTime → AcousticFibre) (C : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (_hz : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => z (t,x)))
    (_hC : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => C (t,x)))
    (_hzW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => z (t,x)))
    (_hCW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => C (t,x)))
    (_hzm : AEStronglyMeasurable z ((timeMeasure T).prod (volume : Measure Space)))
    (_hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (_hfm : AEStronglyMeasurable f ((timeMeasure T).prod (volume : Measure Space)))
    (_hCm : AEStronglyMeasurable C ((timeMeasure T).prod (volume : Measure Space)))
    (_hu : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre))
    (_hf : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre))
    (_hEq : ∀ i, WeakBalanceOn (Ioo 0 T) (fun y => soundFibreCoordinate i (u y))
      (fun y => weightedSoundConservativeFluxRow i (z y) (u y))
      (fun y => soundFibreCoordinate i (f y+C y (u y))))
    (M M₁ : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (_hM : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M i w t u) (M i w t v+M i (e::w) t u))
    (_hM₁ : ∀ i w e (t : Icc (0:ℝ) T) {u v : EnergySpace}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M₁ i w t u) (M₁ i w t v+M₁ i (e::w) t u))
    (_hMt : ∀ i w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (M i w)) (M₁ i w t) (Icc 0 T) t)
    (_hMC : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (M none [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => C (t,x) (q x))
    (_hMA : ∀ (j : Fin 3) (t : Icc (0:ℝ) T) (q : EnergySpace), (M (some j) [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis j) (z (t,x)) (q x))
    (base : AcousticFibre) (_hBase : ‖base‖ ≤ 1)
    (u₀ f₀ : Icc (0:ℝ) T → Space → AcousticFibre)
    (_hu₀ : ∀ t, ContDiff ℝ ∞ (u₀ t))
    (_hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u₀ t)
    (_hF₀ : ∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f₀ t)
    (_hC₀ : ∀ t x, C (t,x) = weightedSoundConservativeLower (conjugatingLogGradient a R x) (z (t,x))
      (fderiv ℝ (fun y => (z (t,y)).fst) x) (fderiv ℝ (fun y => (z (t,y)).snd) x))
    (z₀ z₁ : Icc (0:ℝ) T → Space → AcousticFibre)
    (Z Z₁ : List Space → Trace T EnergySpace)
    (_hz₀ : ∀ t, ContDiff ℝ ∞ (z₀ t)) (_hz₁ : ∀ t, ContDiff ℝ ∞ (z₁ t))
    (_hZW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m z₀)
    (_hZW₁ : ∀ m, HasContinuousBoundedSpatialDerivativesTo m z₁)
    (_hZ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t))
    (_hZ₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z₁ w t))
    (_hZ₀ : ∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] z₀ t)
    (_hZ₁₀ : ∀ t, (Z₁ [] t : Space → AcousticFibre) =ᵐ[volume] z₁ t)
    (_hzEq : ∀ t : Icc (0:ℝ) T, (fun x => z (t,x)) = fun x => base+z₀ t x)
    (_hMC₁ : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (M₁ none [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => weightedSoundConservativeLower (conjugatingLogGradient a R x) (z₁ t x)
        (fderiv ℝ (fun y => (z₁ t y).fst) x) (fderiv ℝ (fun y => (z₁ t y).snd) x) (q x))
    (_hMA₁ : ∀ (i : Fin 3) (t : Icc (0:ℝ) T) (q : EnergySpace),
      (M₁ (some i) [] t q : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPrincipal (axis i) (z₁ t x) (q x)),
    ∀ {A B K Klo : ℝ}, 0 < A → 0 ≤ B → 0 ≤ K → 0 ≤ Klo →
    ‖spatialSobolevTraceSize Z (b+2)‖ ≤ A → ‖spatialSobolevTraceSize Z₁ b‖ ≤ A →
    ‖spatialSobolevTraceSize U j‖ ≤ K*(‖spatialSobolevTraceSize F j‖+B*‖spatialSobolevTraceSize F (b+2)‖) →
    ‖spatialSobolevTraceSize U (b+2)‖ ≤ Klo*‖spatialSobolevTraceSize F (b+2)‖ →
    let mu := D*(2:ℝ)^(9*j^2)
    let H := 6*mu^2*(1+A)^2
    let Bt := ‖spatialSobolevTraceSize Z j‖+‖spatialSobolevTraceSize Z₁ (j-1)‖
    ∃ h : ScaledSoundCorrectionSpace hT.le (zero_lt_one.trans_le hFreq) j,
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT.le (zero_lt_one.trans_le hFreq) 2 j t h = U [] t) ∧
      scaledSlabSoundInitial hT.le (zero_lt_one.trans_le hFreq) j h = acousticScalarL2 (U [] (leftEndpoint hT.le)) ∧
      ‖h‖ ≤ angularFourierFactor*H*(2+K+Klo)*(‖spatialSobolevTraceSize F j‖+
        ‖spatialSobolevTraceSize F₁ (j-1)‖+(B+Bt)*‖spatialSobolevTraceSize F (b+2)‖) := by
  obtain ⟨D,hD,hRate⟩ := exists_physicalWeightedTimeRates_tame
  refine ⟨D,hD,?_⟩
  intro T a R freq hT hR ha hf b j hb hbj U F F₁ hU hF hF₁ hFt z u f C hz hC hzW hCW
    hzm hum hfm hCm hu hhf hEq M M₁ hM hM₁ hMt hMC hMA base hBase u₀ f₀ hu₀ hU₀ hF₀ hC₀
    z₀ z₁ Z Z₁ hz₀ hz₁ hZW hZW₁ hZ hZ₁ hZ₀ hZ₁₀ hzEq hMC₁ hMA₁ A B K Klo hA hB hK hKlo hBZ₀ hBZ₁ hSpace hLow mu H Bt
  let g := conjugatingLogGradient a R
  have hzSub (t : Icc (0:ℝ) T) : (fun x => z (t,x)-base) = z₀ t := by
    rw [show (fun x => z (t,x)-base) = (fun x => z (t,x)) - fun _ => base from rfl, hzEq]
    funext x
    change base+z₀ t x-base = z₀ t x
    abel
  obtain ⟨V,hV,hW,hUV,hVW,hV₀⟩ := exists_soundPhysicalTrace_ratesWithWeightedProducts
    hT U F F₁ hU hF hF₁ hFt z u f C hz hC hzW hCW hzm hum hfm hCm hu hhf hEq
    M M₁ hM hM₁ hMt hMC hMA base g u₀ f₀ hu₀ hU₀ hF₀ hC₀
  let S (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M i) V
  let Q (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M₁ i) U
  let W (w : List Space) := F₁ w+soundConservativeRateTrace (S none) (fun i => S (some i)) w+
    soundConservativeRateTrace (Q none) (fun i => Q (some i)) w
  obtain ⟨v,hv,hvS⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  have hj₂ : j-2+2 = j := Nat.sub_add_cancel (by omega)
  have hj₁ : j-2+1 = j-1 := by omega
  have hmu : 1 ≤ mu := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le (9*j^2))
    rw [pow_zero] at hp
    simpa only [one_mul] using mul_le_mul hD hp zero_le_one (zero_le_one.trans hD)
  have hH : 1 ≤ H := by
    have hp : 1 ≤ mu^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hmu 2
    have ha' : 1 ≤ (1+A)^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right hA.le : 1 ≤ 1+A) 2
    have h₁ : 1 ≤ (6:ℝ)*mu^2 := by linarith only [hp]
    simpa only [one_mul] using mul_le_mul h₁ ha' zero_le_one (zero_le_one.trans h₁)
  have hRates (L : ℝ) (hL : 0 < L) (hLo : ‖spatialSobolevTraceSize U (b+2)‖ ≤ L) :
      max ‖spatialSobolevTraceSize V (j-1)‖ ‖spatialSobolevTraceSize W (j-2)‖ ≤
      H*(‖spatialSobolevTraceSize F j‖+‖spatialSobolevTraceSize F₁ (j-1)‖+
        ‖spatialSobolevTraceSize U j‖+Bt*(‖spatialSobolevTraceSize F (b+2)‖+L)) := by
    have hv₀ (t : Icc (0:ℝ) T) : (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => v [] t x := hv [] t
    have hzRep (t : Icc (0:ℝ) T) (x : Space) : z (t,x)-base = z₀ t x := congrFun (hzSub t) x
    have hMC' (t : Icc (0:ℝ) T) (q : EnergySpace) :
        (M none [] t q : Space → AcousticFibre) =ᵐ[volume] fun x =>
          weightedSoundConservativeLower (g x) (base+z₀ t x)
            (fderiv ℝ (fun y => (base+z₀ t y).fst) x) (fderiv ℝ (fun y => (base+z₀ t y).snd) x) (q x) := by
      filter_upwards [hMC t q] with x hx
      have hA := hC₀ (t:ℝ) x
      rw [hx,hA,show z (t,x) = base+z₀ t x from congrFun (hzEq t) x]
      rw [show (fun y => (z (t,y)).fst) = (fun y => (base+z₀ t y).fst) from congrArg (fun p : Space → AcousticFibre => fun y => (p y).fst) (hzEq t),
          show (fun y => (z (t,y)).snd) = (fun y => (base+z₀ t y).snd) from congrArg (fun p : Space → AcousticFibre => fun y => (p y).snd) (hzEq t)]
    have hMA' (i : Fin 3) (t : Icc (0:ℝ) T) (q : EnergySpace) :
        (M (some i) [] t q : Space → AcousticFibre) =ᵐ[volume] fun x =>
          soundPrincipal (axis i) (base+z₀ t x) (q x) := by
      filter_upwards [hMA i t q] with x hx
      rw [hx,congrFun (hzEq t) x]
    have hr := hRate hT.le hR ha (n := j-2) hb (by omega : b ≤ j-2) base hBase
      z₀ z₁ u₀ (fun t x => v [] t x) f₀ Z Z₁ U V F F₁ hz₀ hz₁ hu₀ (hvS []) hZW hZW₁
      hZ hZ₁ hU hV hF hZ₀ hZ₁₀ hU₀ hv₀ hF₀ hA hL hBZ₀ hBZ₁ hLo
      (fun t => by simpa only [g,hzSub,hzRep] using hV₀ t)
      M M₁ hM hM₁ hMC' hMC₁ hMA' hMA₁
    simp only [hj₂,hj₁] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hH))
    have h' := norm_spatialSobolevTraceSize_monotone F (by omega : j-1 ≤ j)
    have h'' := norm_spatialSobolevTraceSize_monotone F₁ (by omega : j-2 ≤ j-1)
    have hProd := mul_le_mul_of_nonneg_left
      (add_le_add (norm_spatialSobolevTraceSize_monotone F (by omega : b+1 ≤ b+2)) (le_refl L))
        (by positivity : 0 ≤ Bt)
    exact add_le_add (add_le_add (add_le_add h' h'') le_rfl) hProd
  have hBound := soundWeightedTimeRates_le_of_spatialBounds (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hB (by positivity : 0 ≤ Bt) hH hK hKlo hSpace hLow hRates
  let size := H*(2+K+Klo)*(‖spatialSobolevTraceSize F j‖+
    ‖spatialSobolevTraceSize F₁ (j-1)‖+(B+Bt)*‖spatialSobolevTraceSize F (b+2)‖)
  have hSize : 0 ≤ size := (norm_nonneg _).trans (le_max_left _ _ |>.trans hBound)
  obtain ⟨h,hValue,hInitial,hh⟩ := exists_scaledSoundCorrection_of_unscaledTimeBudget hT.le hf j U V W hU hV hW
    hUV hVW hSize ((le_max_left _ _).trans hBound)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hBound))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBound))
  refine ⟨h,hValue,hInitial,hh.trans_eq ?_⟩
  dsimp only [size]
  ring

end ChaplyginBlowup.Acoustic
