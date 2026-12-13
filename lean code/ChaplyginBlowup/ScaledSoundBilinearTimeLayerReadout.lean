import ChaplyginBlowup.ScaledSoundBilinearSourceFromPhysical
import ChaplyginBlowup.ScaledSoundCorrectionTimeLayers

/-! The ordered product consumes the actual adjacent time layers of each
correction at orders j+1 and b. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

/-- The uniform constant of the physical ordered product estimate. -/
def physicalSoundBilinearSourceConstant : ℝ :=
  Classical.choose exists_scaledSoundBilinearSource_of_physicalTraces

theorem physicalSoundBilinearSourceConstant_pos :
    0 < physicalSoundBilinearSourceConstant :=
  (Classical.choose_spec exists_scaledSoundBilinearSource_of_physicalTraces).1

private theorem physicalSoundBilinearSourceBound :
      ∀ {T a R freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ {b j : ℕ}, 3 ≤ b → b+2 ≤ j →
      ∀ (u u₁ v v₁ : Icc (0:ℝ) T → Space → AcousticFibre)
        (U U₁ V V₁ : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (u₁ t)) →
      (∀ t, ContDiff ℝ ∞ (v t)) → (∀ t, ContDiff ℝ ∞ (v₁ t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (U₁ [] t : Space → AcousticFibre) =ᵐ[volume] u₁ t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] v₁ t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U w)) (U₁ w t) (Icc 0 T) t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t) →


      ∀ {Uhi Ulo Vhi Vlo : ℝ},
      ‖spatialSobolevTraceSize U (j+1)‖ ≤ Uhi →
      ‖spatialSobolevTraceSize U₁ j‖ ≤ Uhi →
      ‖spatialSobolevTraceSize U (b+2)‖ ≤ Ulo →
      ‖spatialSobolevTraceSize U₁ (b+1)‖ ≤ Ulo →
      ‖spatialSobolevTraceSize V (j+1)‖ ≤ Vhi →
      ‖spatialSobolevTraceSize V₁ j‖ ≤ Vhi →
      ‖spatialSobolevTraceSize V (b+2)‖ ≤ Vlo →
      ‖spatialSobolevTraceSize V₁ (b+1)‖ ≤ Vlo →
      let B (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
        (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u t x)
          (fderiv ℝ (v t) x (axis i)-(conjugatingLogGradient a R x i) • v t x)
      let H := physicalSoundBilinearSourceConstant*(2:ℝ)^(5*j)*(2:ℝ)^(4*(j+1)^3)*(2:ℝ)^(4*(j+1)^2)
      ∃ S : ScaledSoundSourceSpace hT.le (zero_lt_one.trans_le hf) j,
        (∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT.le (zero_lt_one.trans_le hf) 1 j t S :
          Space → AcousticFibre) =ᵐ[volume] fun x => -(∑ i : Fin 3, B i t x)) ∧
        ‖S‖ ≤ angularFourierFactor*H*max (Uhi*Vlo) (Ulo*Vhi) :=
  (Classical.choose_spec exists_scaledSoundBilinearSource_of_physicalTraces).2

set_option maxHeartbeats 10000000 in
theorem exists_scaledSoundBilinearSource_of_timeLayers
    {T a R freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) {b j : ℕ} (hb : 5 ≤ b) (hj : b ≤ j)
    (U V : Fin 3 → List Space → Trace T EnergySpace)
      (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
      (hV : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => V i w t))
      (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
      (hVt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t)
      (u v : Icc (0:ℝ) T → Space → AcousticFibre) :
    (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (v t)) →
    (∀ t, (U 0 [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
    (∀ t, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      let hp := zero_lt_one.trans_le hf
    let Uj := scaledSoundCorrectionOfTimeLayers hT.le hp (j+1) U hU hUt
    let Ub := scaledSoundCorrectionOfTimeLayers hT.le hp b U hU hUt
    let Vj := scaledSoundCorrectionOfTimeLayers hT.le hp (j+1) V hV hVt
    let Vb := scaledSoundCorrectionOfTimeLayers hT.le hp b V hV hVt
    ∃ S : ScaledSoundSourceSpace hT.le hp j,
      (∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 1 j t S : Space → AcousticFibre) =ᵐ[volume]
        fun x => -(∑ i : Fin 3, (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u t x)
          (fderiv ℝ (v t) x (axis i)-(conjugatingLogGradient a R x i) • v t x))) ∧
        ‖S‖ ≤ angularFourierFactor*(physicalSoundBilinearSourceConstant*(2:ℝ)^(5*j)*
          (2:ℝ)^(4*(j+1)^3)*(2:ℝ)^(4*(j+1)^2))*
          max ((freq^(j+1)*‖Uj‖/angularFourierFactor)*(freq^b*‖Vb‖/angularFourierFactor))
            ((freq^b*‖Ub‖/angularFourierFactor)*(freq^(j+1)*‖Vj‖/angularFourierFactor)) := by
  intro hu hv hu₀ hv₀ hp Uj Ub Vj Vb
  let b' := b-2
  have hb' : 3 ≤ b' := by omega
  have hbEq : b'+2 = b := by omega
  have hbEq' : b'+1 = b-1 := by omega
  have hj' : 1 ≤ j+1 := by omega
  have hUh : ‖spatialSobolevTraceSize (U 0) (j+1)‖ ≤ freq^(j+1)*‖Uj‖/angularFourierFactor ∧
      ‖spatialSobolevTraceSize (U 1) (j)‖ ≤ freq^(j+1)*‖Uj‖/angularFourierFactor := by
    simpa only [show j+1-1 = j by omega] using
      scaledSoundCorrectionOfTimeLayers_physicalBounds hT.le hf hj' U hU hUt
  have hUl : ‖spatialSobolevTraceSize (U 0) (b)‖ ≤ freq^(b)*‖Ub‖/angularFourierFactor ∧
      ‖spatialSobolevTraceSize (U 1) (b-1)‖ ≤ freq^(b)*‖Ub‖/angularFourierFactor := by
    simpa only [id_eq] using
      scaledSoundCorrectionOfTimeLayers_physicalBounds hT.le hf (show 1 ≤ b by omega) U hU hUt
  have hVh : ‖spatialSobolevTraceSize (V 0) (j+1)‖ ≤ freq^(j+1)*‖Vj‖/angularFourierFactor ∧
      ‖spatialSobolevTraceSize (V 1) (j)‖ ≤ freq^(j+1)*‖Vj‖/angularFourierFactor := by
    simpa only [show j+1-1 = j by omega] using
      scaledSoundCorrectionOfTimeLayers_physicalBounds hT.le hf hj' V hV hVt
  have hVl : ‖spatialSobolevTraceSize (V 0) (b)‖ ≤ freq^(b)*‖Vb‖/angularFourierFactor ∧
      ‖spatialSobolevTraceSize (V 1) (b-1)‖ ≤ freq^(b)*‖Vb‖/angularFourierFactor := by
    simpa only [id_eq] using
      scaledSoundCorrectionOfTimeLayers_physicalBounds hT.le hf (show 1 ≤ b by omega) V hV hVt
  obtain ⟨u₁,hu₁₀,hu₁⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U 1) (hU 1)
  obtain ⟨v₁,hv₁₀,hv₁⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (V 1) (hV 1)
  have hUTime (w : List Space) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (U 0 w)) (U 1 w t) (Icc 0 T) t := hUt 0 w t
  have hVTime (w : List Space) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (V 0 w)) (V 1 w t) (Icc 0 T) t := hVt 0 w t
  exact @physicalSoundBilinearSourceBound
    T a R freq hT hf ha ha' hR b' j hb' (by rwa [hbEq]) u
    (fun t x => u₁ [] t x) v (fun t x => v₁ [] t x) (U 0) (U 1) (V 0) (V 1)
    hu (hu₁ []) hv (hv₁ []) (hU 0) (hU 1) (hV 0) (hV 1) hu₀ (hu₁₀ []) hv₀ (hv₁₀ []) hUTime hVTime
    (freq^(j+1)*‖Uj‖/angularFourierFactor) (freq^b*‖Ub‖/angularFourierFactor)
    (freq^(j+1)*‖Vj‖/angularFourierFactor) (freq^b*‖Vb‖/angularFourierFactor)
    hUh.1 hUh.2 (by simpa only [hbEq] using hUl.1) (by simpa only [hbEq'] using hUl.2)
    hVh.1 hVh.2 (by simpa only [hbEq] using hVl.1) (by simpa only [hbEq'] using hVl.2)

end ChaplyginBlowup.Acoustic
