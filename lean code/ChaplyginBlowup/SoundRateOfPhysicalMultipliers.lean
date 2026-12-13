import ChaplyginBlowup.SoundRateWeightedProducts
import ChaplyginBlowup.SpatialMultiplierTraceProduct

/-! A family of actual physical multipliers yields the weighted
linearized rate of one chosen field on every closed time slice. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21500000 in
theorem soundRateOfPhysicalMultipliers_about {T : ℝ} (base : AcousticFibre) (g : Space → Space)
    (z u : Icc (0:ℝ) T → Space → AcousticFibre) (U : List Space → Trace T EnergySpace)
    (hz : ∀ t, ContDiff ℝ ∞ (z t)) (hu : ∀ t, ContDiff ℝ ∞ (u t))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t)
    (M : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hM : ∀ i w e (t : Icc (0:ℝ) T) {q q' : EnergySpace}, IsSpatialWeakDerivative e q q' →
      IsSpatialWeakDerivative e (M i w t q) (M i w t q'+M i (e::w) t q))
    (hM₀ : ∀ t (q : EnergySpace), (M none [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => weightedSoundConservativeLower (g x) (z t x)
        (fderiv ℝ (fun y => (z t y).fst) x) (fderiv ℝ (fun y => (z t y).snd) x) (q x))
    (hM₁ : ∀ i t (q : EnergySpace), (M (some i) [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis i) (z t x) (q x)) :
    let P (i : Option (Fin 3)) := spatialMultiplierTraceProduct (M i) U
    let V := soundConservativeRateTrace (P none) (fun i => P (some i))
    let J (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      fderiv ℝ (u t) x (axis i)-g x i • u t x
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
    ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      ∑ i : Fin 3, (soundPrincipal (axis i) base (J i t x)+
        soundPrincipal (axis i) (z t x-base) (J i t x)+
        soundPrincipal (axis i) (u t x) (fderiv ℝ (fun y => z t y-base) x (axis i))) := by
  intro P V J
  have hP (i : Option (Fin 3)) (m : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun w => P i w t) := by
    obtain ⟨Q,hQ,hLocal⟩ := exists_spatialMultiplierTraceProduct (M i) U
      (fun w e _ t _ _ h => hM i w e t h) (hU m)
    have hEq (w : List Space) : Q w t = P i w t := hQ w t
    simpa only [hEq] using hLocal t
  have hPM (i : Option (Fin 3)) (t : Icc (0:ℝ) T) : P i [] t = M i [] t (U [] t) := by
    simp [P,spatialMultiplierTraceProduct,derivativePartitions]
  refine ⟨fun m t => hasSpatialWeakDerivativesTo_soundConservativeRateTrace (P none)
    (fun i => P (some i)) t (hP none m t) (fun i => hP (some i) (m+1) t),?_⟩
  intro t
  have hB : (P none [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      (0:AcousticFibre)+weightedSoundConservativeLower (g x) (z t x)
        (fderiv ℝ (fun y => (z t y).fst) x) (fderiv ℝ (fun y => (z t y).snd) x) (u t x) := by
    rw [hPM]
    filter_upwards [hM₀ t (U [] t),hU₀ t] with x hx huX
    simp only [hx,huX,zero_add]
  have hA (i : Fin 3) : (P (some i) [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis i) (z t x) (u t x) := by
    rw [hPM]
    filter_upwards [hM₁ i t (U [] t),hU₀ t] with x hx huX
    rw [hx,huX]
  have hRate := soundConservativeRateTrace_base_ae_symmetric t (P none) (fun i => P (some i))
    (z t) (u t) (fun _ => 0) g (hz t) (hu t) (fun i => hP (some i) 1 t) hA hB
  filter_upwards [hRate] with x hx
  have hAlg := soundSpatialRate_eq_weightedProducts ((hz t).differentiable (by simp) x) (U := u t) 0 base (g x)
  exact hx.trans (by simpa only [zero_add] using hAlg)

end ChaplyginBlowup.Acoustic
