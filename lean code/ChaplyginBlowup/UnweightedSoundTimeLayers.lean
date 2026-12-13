import ChaplyginBlowup.FixedSpatialMultiplierTimeLayers
import ChaplyginBlowup.WeightedBackgroundReciprocalConversion

/-! Undo the physical spatial weight on the same complete time-jet family,
at both endpoints and through every strong time layer. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9500000 in
theorem exists_unweightedSoundTimeLayers {T a R : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (q : ℕ)
    (U : Fin (q+1) → List Space → Trace T EnergySpace)
    (hU : ∀ i n t, HasSpatialWeakDerivativesTo n (fun w => U i w t))
    (hUt : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ∃ V : Fin (q+1) → List Space → Trace T EnergySpace,
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun w => V i w t)) ∧
      (∀ i t, (V i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => (conjugatingWeight a R x)⁻¹ • U i [] t x) ∧
      (∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t) ∧
      ∀ i n, ‖spatialSobolevTraceSize (V i) n‖ ≤
        (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize (U i) n‖ := by
  let χ (x : Space) := (conjugatingWeight a R x)⁻¹
  have hχ : ContDiff ℝ ∞ χ := (conjugatingWeight_contDiff a R).inv
    (fun x => (conjugatingWeight_pos a R x).ne')
  let C : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ AcousticFibre)
  let A (x : Space) := C (χ x)
  have hA : ContDiff ℝ ∞ A := C.contDiff.comp hχ
  choose B hB using fun w : List Space => conjugatingWeight_reciprocal_ordered_spatiallyBounded ha ha' hR w
  have hBound (w : List Space) (x : Space) : ‖orderedDerivative w A x‖ ≤ ‖C‖*B w := by
    change ‖orderedDerivative w (⇑C ∘ χ) x‖ ≤ ‖C‖*B w
    rw [orderedDerivative_map isOpen_univ w C hχ.contDiffOn (mem_univ x)]
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB w x) (norm_nonneg _))
  obtain ⟨V,hV,hV₀,hVt⟩ :=
    exists_fixedSpatialMultiplier_sobolevTimeLayers hT q A hA (fun w => ‖C‖*B w) hBound U hU hUt
  have hBase (i : Fin (q+1)) (t : Icc (0:ℝ) T) :
      (V i [] t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • U i [] t x := hV₀ i t
  exact ⟨V,hV,hBase,hVt,fun i =>
    norm_physicalTraceSize_le_of_conjugatingWeight hT ha ha' hR (V i) (U i) (hV i) (hU i) (hBase i)⟩

end ChaplyginBlowup.Acoustic
