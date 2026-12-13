import ChaplyginBlowup.SoundPhysicalRatesWeightedProducts
import ChaplyginBlowup.ClassicalSoundCorrectionFromWeightedRate

/-! Recover the classical linear solution directly from the conservative
weak equations of the same weighted inverse. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 39000000 in
theorem exists_classicalSoundCorrection_of_weightedConservativeWeakBalance
    {T : ℝ} (hT : 0 < T) (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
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
    (u₀ f₀ : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu₀ : ∀ t, ContDiff ℝ ∞ (u₀ t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u₀ t)
    (hF₀ : ∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f₀ t)
    (hC₀ : ∀ t x, C (t,x) = weightedSoundConservativeLower (conjugatingLogGradient a R x) (z (t,x))
      (fderiv ℝ (fun y => (z (t,y)).fst) x) (fderiv ℝ (fun y => (z (t,y)).snd) x))
    (hfSmooth : ∀ t, Continuous (f₀ t))
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x))
    (hcS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hvS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hzEq : ∀ (t : Icc (0:ℝ) T) x, z (t,x) = energyPairMap (c (t,x),v (t,x))) :
    ∃ (vCorr : SpaceTime → Space) (cCorr : SpaceTime → ℝ),
      ContDiff ℝ 2 vCorr ∧ ContDiff ℝ 2 cCorr ∧
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => vCorr (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => cCorr (t,x))) ∧
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • energyPairMap (cCorr (t,x),vCorr (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, let L := soundLinearization v c vCorr cCorr (t,x);
        conjugatingWeight a R x • energyPairMap (L.2,L.1) = f₀ t x) ∧
      (acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 → ∀ x, cCorr (0,x) = 0) := by
  let g := conjugatingLogGradient a R
  obtain ⟨V,hV,hW,hUV,hVW,hV₀⟩ := exists_soundPhysicalTrace_ratesWithWeightedProducts
    hT U F F₁ hU hF hF₁ hFt z u f C hz hC hzW hCW hzm hum hfm hCm hu hf hEq
    M M₁ hM hM₁ hMt hMC hMA 0 g u₀ f₀ hu₀ hU₀ hF₀ hC₀
  have hRate (t : Icc (0:ℝ) T) : (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      f₀ t x+∑ i : Fin 3, (soundPrincipal (axis i) (energyPairMap (c (t,x),v (t,x)))
        (fderiv ℝ (u₀ t) x (axis i)-(g x i) • u₀ t x)+
        soundPrincipal (axis i) (u₀ t x)
          (fderiv ℝ (fun y : Space => energyPairMap (c (t,y),v (t,y))) x (axis i))) := by
    have hZ (t : Icc (0:ℝ) T) : (fun y : Space => z (t,y)-0) =
        fun y => energyPairMap (c (t,y),v (t,y)) := by
      funext y
      rw [sub_zero,hzEq]
    filter_upwards [hV₀ t] with x hx
    simpa only [map_zero,zero_apply,zero_add,hZ,sub_zero,hzEq] using hx
  exact exists_classicalSoundCorrection_from_weightedRate hT a hR c v U V _ hU hV hW hUV hVW
    u₀ f₀ hu₀ hfSmooth hU₀ hc hv hcS hvS hRate

end ChaplyginBlowup.Acoustic
